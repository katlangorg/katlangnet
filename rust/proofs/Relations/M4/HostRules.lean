import Relations.M4.DeclarationOrder
import Relations.M4.HeadRules
import Relations.M4.Priority

/-! Rules of the last admission stage. They speak of the unfolded tree:
every occurrence of a shared part is judged in its own lexical context,
in written order. They mention no memo, no table of contexts and no
work list.

A lexical context lists the declaring bodies around a place, innermost
first. Only bodies that can take part in an alias chain are listed. Such
a body declares a name that starts some alias target of the submission. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

abbrev Path := List graph.Instance

/-- An algorithm together with the declarations that enclose it. -/
structure Place where
  id : graph.Instance
  path : Path

def body (g : graph.Graph) (i : graph.Instance) : Option graph.Algorithm := g.bodies.val[i.val]?

def rooted (g : graph.Graph) (i : graph.Instance) : Bool := (body g i).any (·.module.isSome)

/-- Nothing around a loaded module reaches it. -/
def outside (g : graph.Graph) (i : graph.Instance) (p : Path) : Path := if rooted g i then [] else p

def inside (g : graph.Graph) (keep : graph.Instance → Bool) (i : graph.Instance) (p : Path) : Path :=
  if keep i then i :: outside g i p else outside g i p

/-- The first declaration of a name. A body that waits for its module
declares nothing yet. -/
def declared (g : graph.Graph) (i : graph.Instance) (n : graph.Name) : Option graph.Instance :=
  (body g i).bind fun a => if a.pending then none else
    (a.properties.val.filterMap fun m => g.members.val[m.val]?).findSome?
      fun p => if p.name = n then some p.body else none

def lexical (g : graph.Graph) (n : graph.Name) : Path → Option Place
  | [] => none
  | i::p => match declared g i n with
    | some j => some ⟨j,i::p⟩
    | none => lexical g n p

def member (g : graph.Graph) (keep : graph.Instance → Bool) (here : Place) (n : graph.Name) :
    Option Place :=
  (declared g here.id n).map fun j => ⟨j,inside g keep here.id here.path⟩

def follow (g : graph.Graph) (keep : graph.Instance → Bool) : List graph.Name → Place → Option Place
  | [], here => some here
  | n::ns, here => (member g keep here n).bind (follow g keep ns)

/-- The head of a member path and its names from the head outwards. -/
inductive Spine (g : graph.Graph) : graph.Node → graph.Node → List graph.Name → Prop where
  | head {n e} : g.nodes.val[n.val]? = some e → (∀ r m s f, e.term ≠ .Dot r m s none f) →
      Spine g n n []
  | dot {n e r m s f h ns} : g.nodes.val[n.val]? = some e → e.term = .Dot r m s none f →
      Spine g r h ns → Spine g n h (ns ++ [m])

/-- Only a name or the receiver of a member path starts a static path. -/
def origin (g : graph.Graph) (t : graph.Term) (alone : Bool) (p : Path) : Option Place :=
  match t with
  | .Read n => lexical g n p
  | .Block i => if alone then none else some ⟨i,p⟩
  | _ => none

/-- What an alias target denotes in the context around the target. -/
inductive Denotes (g : graph.Graph) (keep : graph.Instance → Bool) (p : Path) (t : graph.Node) :
    Option Place → Prop where
  | path {h ns e} : Spine g t h ns → g.nodes.val[h.val]? = some e →
      Denotes g keep p t (((origin g e.term ns.isEmpty p).bind (follow g keep ns)).map
        fun x => ⟨x.id,outside g x.id x.path⟩)

def target (g : graph.Graph) (i : graph.Instance) : Option graph.Node :=
  (body g i).bind fun a => match a.kind with
    | .Alias t _ _ => some t
    | _ => none

/-- An alias chain. The result names the target that leads back to a
place on the chain. A chain that leaves the static paths, or that ends
at an algorithm of its own, has no such target. -/
inductive Chain (g : graph.Graph) (keep : graph.Instance → Bool) :
    List Place → Option graph.Node → Option Place → Option graph.Node → Prop where
  | left {seen last} : Chain g keep seen last none none
  | ends {seen last x} : target g x.id = none → Chain g keep seen last (some x) none
  | back {seen last x t} : target g x.id = some t → x ∈ seen → Chain g keep seen last (some x) last
  | hop {seen last x t next out} : target g x.id = some t → x ∉ seen →
      Denotes g keep (inside g keep x.id x.path) t next →
      Chain g keep (x::seen) (some t) next out → Chain g keep seen last (some x) out

def refuse (v : admission.Violation) (s : Option graph.Site) : admission.Verdict := .Refused ⟨v,s⟩

open HeadRules in
/-- The rules of one ordinary head, in order. The list can come from a
written head, an inferred one or a clause body. -/
def ordinary (written : Bool) (ps : List graph.Pattern) (xs : List Item) (rows : Nat) :
    Option admission.Verdict :=
  if xs.any (fun x => literal x.pattern) then some .Malformed
  else if xs.any lone then
    some (refuse .SingletonSequence ((xs.find? lone).bind (·.pattern.written)))
  else if (crowded ps xs).isSome then some (refuse .MultipleCollecting none)
  else if (clash collects [] (captures xs)).isSome then some (refuse .RepeatedCollecting none)
  else if misplaced xs then some (refuse .InvalidMeta none)
  else if !ps.isEmpty && rows == 0 then
    some (refuse .MissingOutput (if written then (xs.find? bound).bind (·.pattern.written) else none))
  else none

/-- One clause of a family. -/
structure Clause where
  items : List graph.Pattern
  forest : List HeadRules.Item
  arity : Usize
  rows : Usize

/-- The first clause whose count differs from the first clause's. -/
def uneven (f : Clause → Usize) : List Clause → Option (Usize × Usize)
  | [] => none
  | c::cs => (cs.find? fun d => decide (f d ≠ f c)).map fun d => (f c,f d)

open HeadRules in
/-- The rules of a clause family. Each rule reads every head before the
next rule starts. -/
def grouped (title : Option graph.Name) (cs : List Clause) : Option admission.Verdict :=
  if cs.any (fun c => c.forest.any fun x => packed x.pattern) then some .Malformed
  else match cs.findSome? (fun c => c.forest.find? lone) with
  | some x => some (refuse .SingletonSequence x.pattern.written)
  | none =>
    if cs.any (fun c => (crowded c.items c.forest).isSome) then some (refuse .MultipleCollecting none)
    else if cs.any (fun c => c.forest.any fun x => x.outer && gathers x.pattern) then
      some (refuse .DirectCollector none)
    else if cs.any (fun c => (clash collects [] (captures c.forest)).isSome) then
      some (refuse .RepeatedCollecting none)
    else if cs.any (fun c => c.forest.any fun x => (capture x.pattern).any fun b => refers b.mode) then
      some (refuse .MetaClause none)
    else ((uneven (·.arity) cs).map fun n => refuse (.BranchArity title n.1 n.2) none).or
      ((uneven (·.rows) cs).map fun n => refuse (.BranchOutput title n.1 n.2) none)

/-- An alias has one output row, its target. -/
inductive Rows (g : graph.Graph) (i : graph.Instance) : Usize → Prop where
  | «alias» {k} : target g i ≠ none → k.val = 1 → Rows g i k
  | written {a xs k} : body g i = some a → target g i = none →
      g.rows.val[a.output.val]? = some xs → k.val = xs.val.length → Rows g i k

structure Read (g : graph.Graph) (arm : graph.Arm) (c : Clause) : Prop where
  items : ∃ xs, g.patterns.val[arm.patterns.val]? = some xs ∧ xs.val = c.items
  forest : HeadRules.Unfold g true c.items c.forest
  arity : c.arity.val = c.items.length
  rows : Rows g arm.body c.rows

/-- A static path, or one row that names a parameter. -/
def shaped (t : graph.Term) : Bool :=
  match t with
  | .Read _ | .Parameter _ => true
  | .Dot _ _ _ none _ => true
  | _ => false

def siteOf (g : graph.Graph) (n : graph.Node) : Option graph.Site := (g.nodes.val[n.val]?).bind (·.site)

def signed : graph.Definition → Option Bool
  | .Written => some true
  | .Inferred | .Branch => some false
  | _ => none

/-- The first rule that one algorithm itself breaks, apart from its parts. -/
inductive Breaks (g : graph.Graph) (keep : graph.Instance → Bool) (i : graph.Instance) (p : Path)
    (title : Option graph.Name) : Option admission.Verdict → Prop where
  | ordinary {a w ps xs rows} : body g i = some a → signed a.kind = some w →
      g.patterns.val[a.parameters.val]? = some ps → HeadRules.Unfold g true ps.val xs →
      g.rows.val[a.output.val]? = some rows →
      Breaks g keep i p title (ordinary w ps.val xs rows.val.length)
  | family {a cs} : body g i = some a → a.kind = .Family → List.Forall₂ (Read g) a.arms.val cs →
      Breaks g keep i p title (grouped title cs)
  | native {a c} : body g i = some a → a.kind = .Native c → Breaks g keep i p title none
  | shape {t e} : target g i = some t → g.nodes.val[t.val]? = some e → shaped e.term = false →
      Breaks g keep i p title (some (refuse (.InvalidAlias t) e.site))
  | chain {t e out} : target g i = some t → g.nodes.val[t.val]? = some e → shaped e.term = true →
      Chain g keep [] none (some ⟨i,outside g i p⟩) out →
      Breaks g keep i p title (out.map fun n => refuse (.AliasCycle n) (siteOf g n))

/-- One occurrence of a part. The name is that of the nearest enclosing
property, if no expression stands between. -/
structure Frame where
  part : Part
  path : Path
  title : Option graph.Name

/-- The parts below an occurrence, in written order. The declared names
follow the row of opened providers. -/
def below (p : Path) (names : List graph.Name) (title : Option graph.Name) (arcs : List Arc) :
    List Frame :=
  arcs.mapIdx fun k e => ⟨e.part,p,match e.part, k with
    | .Body _, .succ k => (names[k]?).or title
    | _, _ => title⟩

def Names (g : graph.Graph) (a : graph.Algorithm) (names : List graph.Name) : Prop :=
  List.Forall₂ (fun m n => ∃ p, g.members.val[m.val]? = some p ∧ p.name = n) a.properties.val names

/-- The context that a supplied parent and its own parents give to what
they declare. -/
inductive Around (g : graph.Graph) (keep : graph.Instance → Bool) : Option graph.Parent → Path → Prop where
  | root : Around g keep none []
  | level {q v a p} : g.levels.val[q.val]? = some v → body g v.view = some a →
      Around g keep a.parent p → Around g keep (some q) (inside g keep v.view p)

inductive Below (g : graph.Graph) (keep : graph.Instance → Bool) : Frame → List Frame → Prop where
  | body {i p n a arcs names} : body g i = some a → a.pending = false →
      Children g true (.Body i) arcs → Names g a names →
      Below g keep ⟨.Body i,p,n⟩ (below (inside g keep i p) names n arcs)
  | waiting {i p n a} : body g i = some a → a.pending = true →
      Below g keep ⟨.Body i,p,n⟩ (a.parent.toList.map fun q => ⟨.Level q,[],none⟩)
  | level {q p n v a r arcs names} : g.levels.val[q.val]? = some v → body g v.view = some a →
      Children g true (.Level q) arcs → Names g a names → Around g keep (some q) r →
      Below g keep ⟨.Level q,p,n⟩ (below r names none arcs)
  | expr {k p n arcs} : Children g true (.Expr k) arcs →
      Below g keep ⟨.Expr k,p,n⟩ (below p [] none arcs)
  | rows {r b p n arcs} : Children g true (.Rows r b) arcs →
      Below g keep ⟨.Rows r b,p,n⟩ (below p [] n arcs)
  | head {q p n} : Below g keep ⟨.Head q,p,n⟩ []
  | patterns {q p n} : Below g keep ⟨.Patterns q,p,n⟩ []

/-- Only an algorithm has rules of its own. -/
inductive Fault (g : graph.Graph) (keep : graph.Instance → Bool) : Frame → Option admission.Verdict → Prop where
  | body {i p n a out} : body g i = some a → a.pending = false → Breaks g keep i p n out →
      Fault g keep ⟨.Body i,p,n⟩ out
  | waiting {i p n a} : body g i = some a → a.pending = true → Fault g keep ⟨.Body i,p,n⟩ none
  | other {f} : (∀ i, f.part ≠ .Body i) → Fault g keep f none

/-- The verdict of a list of occurrences: the first fault in written
order, a part before what it contains. -/
inductive Judges (g : graph.Graph) (keep : graph.Instance → Bool) :
    List Frame → admission.Verdict → Prop where
  | done : Judges g keep [] .Admitted
  | fault {f fs v} : Fault g keep f (some v) → Judges g keep (f::fs) v
  | pass {f fs cs v} : Fault g keep f none → Below g keep f cs → Judges g keep (cs ++ fs) v →
      Judges g keep (f::fs) v

/-- An algorithm of the submission: one of its bodies, or one that a
supplied parent shows. -/
def Submitted (g : graph.Graph) (d : ParentGraph.Network) (root : Part) (i : graph.Instance) : Prop :=
  ∃ p, ParentGraph.Reached d root p ∧ Admit.Walk.stored g p = some i

/-- A path starts with this name. -/
def Leads (g : graph.Graph) (t : graph.Node) (n : graph.Name) : Prop :=
  ∃ h ns e, Spine g t h ns ∧ g.nodes.val[h.val]? = some e ∧ e.term = .Read n

/-- A listed body belongs to the submission and declares a name that
starts some alias target of the submission. -/
def Listed (g : graph.Graph) (d : ParentGraph.Network) (root : Part) (i : graph.Instance) : Prop :=
  Submitted g d root i ∧ ∃ j t n, Submitted g d root j ∧ target g j = some t ∧ Leads g t n ∧
    (declared g i n).isSome

/-- The last admission stage, stated from the submission. -/
def Validated (g : graph.Graph) (d : ParentGraph.Network) (e : host.Entry) (v : admission.Verdict) : Prop :=
  ∃ keep : graph.Instance → Bool, (∀ i, keep i = true ↔ Listed g d (Admit.start e) i) ∧
    Judges g keep [⟨Admit.start e,[],none⟩] v

end RustM4.HostRules
