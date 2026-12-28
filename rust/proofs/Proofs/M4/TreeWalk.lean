import Proofs.M4.TreeRules

/-! The stored rules and the canonical validation visit one tree in one
order. The correspondence follows a given verdict of the stored rules, so
it assumes no table and no canonical outcome. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef CondBranch ScopeCtx Ident)
open HostRules (Path Frame Below Around Fault Judges Submitted inside outside)
open CoreTree (Item Job plain)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {keep : graph.Instance → Bool} {S : graph.Instance → Prop} {l : Admit.Labels}
  {d : Network} {root : preflight.Part}

/-- A part of the graph and an item of the canonical tree. -/
inductive Twin (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String) :
    preflight.Part → Item → Prop where
  | expr {n e} : View g acc word (.node n) (.expr e) → Twin g acc word (.Expr n) (.expr e)
  | rows {r b es} : View g acc word (.bundle r) (.rows es) → Twin g acc word (.Rows r b) (.rows es)
  | body {i a} : View g acc word (.body i) (.body a) → Twin g acc word (.Body i) (.body a)
  | level {q s} : View g acc word (.parent (some q)) (.parent (some s)) →
      Twin g acc word (.Level q) (.level s)
  | head {p} : Twin g acc word (.Head p) .leaf
  | patterns {p} : Twin g acc word (.Patterns p) .leaf

/-- An occurrence in the graph and a canonical place. A supplied parent
starts a context and a name of its own. -/
structure Pair (g : graph.Graph) (acc : List host.Access) (l : Admit.Labels)
    (keep : graph.Instance → Bool) (S : graph.Instance → Prop) (f : Frame) (j : Job) : Prop where
  twin : Twin g acc l.word f.part j.item
  around : (∀ q, f.part ≠ .Level q) →
    Linked g acc l.word keep S f.path j.chain ∧ Admit.label l f.title = j.title

theorem pair_of {e : Arc} {x : Item} {p : Path} {c : List Algorithm} {t : Option graph.Name}
    {k : Ident} (link : Linked g acc l.word keep S p c) (named : Admit.label l t = k)
    (h : Twin g acc l.word e.part x) : Pair g acc l keep S ⟨e.part,p,t⟩ ⟨x,c,k⟩ :=
  ⟨h,fun _ => ⟨link,named⟩⟩

/-- The frame of the arc at one place after the first. -/
def entry (p : Path) (names : List graph.Name) (t : Option graph.Name) (k : Nat) (e : Arc) : Frame :=
  ⟨e.part,p,match e.part with
    | .Body _ => (names[k]?).or t
    | _ => t⟩

theorem entry_plain (p : Path) (t : Option graph.Name) (arcs : List Arc) :
    arcs.mapIdx (entry p [] t) = arcs.map fun e => ⟨e.part,p,t⟩ := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_mapIdx,List.getElem?_map]
  cases arcs[k]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some,entry,List.getElem?_nil,Option.none_or]
    congr 2
    split <;> rfl

theorem below_plain (p : Path) (t : Option graph.Name) (arcs : List Arc) :
    HostRules.below p [] t arcs = arcs.map fun e => ⟨e.part,p,t⟩ := by
  apply List.ext_getElem?
  intro k
  rw [HostRules.below,List.getElem?_mapIdx,List.getElem?_map]
  cases arcs[k]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some,List.getElem?_nil,Option.none_or]
    congr 2
    split <;> rfl

theorem below_first (p : Path) (names : List graph.Name) (t : Option graph.Name) (r : graph.Rows)
    (b : Bool) (s : Option graph.Site) (arcs : List Arc) :
    HostRules.below p names t (⟨.Rows r b,s⟩::arcs) =
      ⟨.Rows r b,p,t⟩ :: arcs.mapIdx (entry p names t) := by
  rw [HostRules.below,List.mapIdx_cons]
  congr 2
  funext k e
  simp only [entry]
  congr 1
  split <;> simp_all

theorem members_pair {ids : List graph.Member} {ms : List Arc} {names : List graph.Name}
    {ds : List PropDef} (props : List.Forall₂ (memberEdge g) ids ms)
    (named : List.Forall₂ (fun m n => ∃ p, g.members.val[m.val]? = some p ∧ p.name = n) ids names)
    (view : View g acc l.word (.members ids) (.members ds)) {p : Path} {c : List Algorithm}
    (link : Linked g acc l.word keep S p c) {t : Option graph.Name} {rest : List Arc}
    {js : List Job}
    (tail : List.Forall₂ (Pair g acc l keep S) (rest.map fun e => ⟨e.part,p,t⟩) js) :
    List.Forall₂ (Pair g acc l keep S) ((ms ++ rest).mapIdx (entry p names t))
      (CoreTree.members c ds ++ js) := by
  induction props generalizing names ds with
  | nil =>
    cases named
    cases view
    rw [List.nil_append,entry_plain]
    exact tail
  | cons first _ ih =>
    cases named with
    | @cons _ n _ names one named =>
      cases view with
      | members_cons get _ _ body view =>
        obtain ⟨v,x,get',_,rfl⟩ := first
        obtain ⟨v',get'',rfl⟩ := one
        rw [get] at get' get''
        cases get'
        cases get''
        rw [List.cons_append,List.mapIdx_cons]
        refine .cons ⟨.body body,fun _ => ⟨link,rfl⟩⟩ ?_
        exact ih named view

theorem arms_pair {xs : List graph.Arm} {bs : List CondBranch}
    (view : View g acc l.word (.arms xs) (.arms bs)) {p : Path} {c : List Algorithm}
    (link : Linked g acc l.word keep S p c) {t : Option graph.Name} {k : Ident}
    (named : Admit.label l t = k) :
    List.Forall₂ (Pair g acc l keep S) ((arms xs).map fun e => ⟨e.part,p,t⟩)
      (bs.flatMap fun b => [⟨.leaf,c,k⟩,⟨.body b.body,c,k⟩]) := by
  induction xs generalizing bs with
  | nil => cases view; exact .nil
  | cons x xs ih =>
    cases view with
    | arms_cons _ _ body view =>
      exact .cons (pair_of (e := bare (.Head x.patterns)) link named .head)
        (.cons (pair_of (e := bare (.Body x.body)) link named (.body body)) (ih view))

theorem void_view {b : graph.Rows} (h : Void g b) : View g acc word (.bundle b) (.rows []) := by
  obtain ⟨v,get,empty⟩ := h
  exact .bundle get (by rw [empty]; exact .nil)

theorem payload_pair {i : graph.Instance} {x : graph.Algorithm} {a : Algorithm}
    (view : View g acc l.word (.body i) (.body a)) (stored' : g.bodies.val[i.val]? = some x)
    {p : Path} {c : List Algorithm} (link : Linked g acc l.word keep S p c) {t : Option graph.Name}
    {k : Ident} (named : Admit.label l t = k) :
    List.Forall₂ (Pair g acc l keep S) ((payload x).map fun e => ⟨e.part,p,t⟩)
      (CoreTree.payload a c k) := by
  have two {es : List Expr} (rows : View g acc l.word (.bundle x.output) (.rows es)) :
      List.Forall₂ (Pair g acc l keep S)
        ([bare (.Rows x.output false),bare (.Patterns x.parameters)].map fun e => ⟨e.part,p,t⟩)
        [⟨.rows es,c,k⟩,⟨.leaf,c,k⟩] :=
    .cons (pair_of (e := bare (.Rows x.output false)) link named (.rows rows))
      (.cons (pair_of (e := bare (.Patterns x.parameters)) link named .patterns) .nil)
  cases view with
  | ordinary whole kind _ _ _ _ rows _ =>
    rw [whole.stored] at stored'
    cases stored'
    have : payload x = [bare (.Rows x.output false),bare (.Patterns x.parameters)] := by
      unfold payload
      split
      · next eq => rw [eq] at kind; cases kind
      · next eq => rw [eq] at kind; cases kind
      · rfl
    rw [this]
    exact two rows
  | family whole kind _ _ _ arms _ =>
    rw [whole.stored] at stored'
    cases stored'
    rw [payload,kind]
    exact arms_pair arms link named
  | «alias» whole kind _ _ row _ =>
    rw [whole.stored] at stored'
    cases stored'
    rw [payload,kind]
    exact .cons (pair_of (e := rowEdge _) link named (.expr row)) .nil
  | native whole kind _ _ _ void _ _ =>
    rw [whole.stored] at stored'
    cases stored'
    rw [payload,kind]
    exact two (void_view void)

theorem parents_pair {x : graph.Algorithm} {s : Option ScopeCtx}
    (view : View g acc l.word (.parent x.parent) (.parent s)) {p : Path} {t : Option graph.Name} :
    List.Forall₂ (Pair g acc l keep S) ((parents x).map fun e => ⟨e.part,p,t⟩)
      (CoreTree.above s) := by
  rw [parents]
  generalize x.parent = o at view
  cases o with
  | none => cases view; exact .nil
  | some q =>
    cases s with
    | none => cases view
    | some s => exact .cons ⟨.level view,fun no => (no q rfl).elim⟩ .nil

/-- The parts that every stored algorithm and its canonical form share. -/
theorem parts {i : graph.Instance} {a : Algorithm} (view : View g acc word (.body i) (.body a)) :
    ∃ x, g.bodies.val[i.val]? = some x ∧ x.pending = false ∧
      View g acc word (.bundle x.opens) (.rows a.opens) ∧
      View g acc word (.members x.properties.val) (.members a.props) ∧
      View g acc word (.parent x.parent) (.parent a.parent) := by
  cases view with
  | ordinary whole _ _ _ opens props _ up => exact ⟨_,whole.stored,whole.live,opens,props,up⟩
  | family whole _ none' _ opens _ up =>
    exact ⟨_,whole.stored,whole.live,opens,by rw [none']; exact .members_nil,up⟩
  | «alias» whole _ opens props _ up => exact ⟨_,whole.stored,whole.live,opens,props,up⟩
  | native whole _ none' top void _ _ _ =>
    exact ⟨_,whole.stored,whole.live,void_view void,by rw [none']; exact .members_nil,
      by rw [top]; exact .root⟩

theorem body_pair {i : graph.Instance} {a : Algorithm} (view : View g acc l.word (.body i) (.body a))
    {x : graph.Algorithm} (stored' : g.bodies.val[i.val]? = some x) {arcs : List Arc}
    (kids : Children g true (.Body i) arcs) {names : List graph.Name} (named : HostRules.Names g x names)
    {p : Path} {c : List Algorithm} (link : Linked g acc l.word keep S p (c ++ [a]))
    {t : Option graph.Name} {k : Ident} (title : Admit.label l t = k) :
    List.Forall₂ (Pair g acc l keep S) (HostRules.below p names t arcs)
      (CoreTree.below ⟨.body a,c,k⟩) := by
  obtain ⟨x',get,_,opens,props,up⟩ := parts view
  rw [stored'] at get
  cases get
  have around : CoreTree.inner a c = c ++ [a] := by rw [CoreTree.inner,outer_view view]
  cases kids with
  | @body _ x' ms get edges _ =>
    rw [stored'] at get
    cases get
    have shape : bodyEdges x ms true =
        ⟨.Rows x.opens false,none⟩ :: (ms ++ (payload x ++ parents x)) := by
      simp [bodyEdges,contents,bare]
    rw [shape,below_first,CoreTree.below]
    simp only [around,List.append_assoc]
    refine .cons (pair_of (e := bare (.Rows x.opens false)) link title (.rows opens)) ?_
    refine members_pair edges named props link ?_
    rw [List.map_append]
    exact List.rel_append (payload_pair view stored' link title) (parents_pair up)

theorem level_pair {q : graph.Parent} {s : ScopeCtx}
    (view : View g acc l.word (.parent (some q)) (.parent (some s))) {v : graph.HostLevel}
    (get : g.levels.val[q.val]? = some v) {x : graph.Algorithm}
    (stored' : g.bodies.val[v.view.val]? = some x) {arcs : List Arc}
    (kids : Children g true (.Level q) arcs) {names : List graph.Name}
    (named : HostRules.Names g x names) {p : Path}
    (link : Linked g acc l.word keep S p s.staticChain) {c : List Algorithm} {k : Ident} :
    List.Forall₂ (Pair g acc l keep S) (HostRules.below p names none arcs)
      (CoreTree.below ⟨.level s,c,k⟩) := by
  cases view with
  | level get' _ _ whole kind _ _ void opens props up =>
    rw [get] at get'
    cases get'
    have same := whole.stored
    rw [stored'] at same
    cases same
    cases kids with
    | @level _ v' x' ms get' stored'' edges _ =>
      rw [get] at get'
      cases get'
      rw [stored'] at stored''
      cases stored''
      have shape : levelEdges x ms true = ⟨.Rows x.opens false,none⟩ :: (ms ++ parents x) := by
        simp [levelEdges,levelContents,bare]
      rw [shape,below_first,CoreTree.below]
      refine .cons (pair_of (e := bare (.Rows x.opens false)) link rfl (.rows opens)) ?_
      exact members_pair edges named props link (parents_pair up)

theorem arrived (table : Table g d) (here : root ∈ d.nodes) {p : preflight.Part}
    (r : Reached d root p) : p ∈ d.nodes := by
  induction r with
  | here => exact here
  | next _ mem ih =>
    obtain ⟨e,there,rfl⟩ := List.mem_map.mp mem
    exact table.closed _ ih e there

theorem edge_reached (table : Table g d) (here : root ∈ d.nodes) {p : preflight.Part}
    (r : Reached d root p) {arcs : List Arc} (kids : Children g true p arcs) {e : Arc}
    (mem : e ∈ arcs) : Reached d root e.part :=
  .next r (List.mem_map.mpr
    ⟨e,HostRules.children_same kids (table.read _ (arrived table here r)) ▸ mem,rfl⟩)

theorem chain_shape (s : Option ScopeCtx) (xs : List Ident) (os : List Expr) (ds : List PropDef)
    (id : Option KatLang.PropertyIdentity) :
    (ScopeCtx.mk s xs os ds [] [] none id).staticChain =
      (match s with | none => [] | some s => s.staticChain) ++ [.mk none [] os ds [] none] := by
  cases s <;> simp only [ScopeCtx.staticChain]

/-- What a supplied parent and its own parents declare is the canonical
chain of that parent. -/
theorem around_linked (table : Table g d) (here : root ∈ d.nodes) {o : Option graph.Parent}
    {r : Path} (up : Around g keep o r) :
    ∀ {q s}, o = some q → Reached d root (.Level q) →
      View g acc word (.parent (some q)) (.parent (some s)) →
      Linked g acc word keep (Submitted g d root) r s.staticChain := by
  induction up with
  | root => intro _ _ eq; cases eq
  | @level q v a p get stored' up ih =>
    intro q' s eq reach view
    cases eq
    cases view with
    | @level _ v' a' ps xs os ds s get' _ _ whole _ _ _ _ _ props next =>
      rw [get] at get'
      cases get'
      rw [HostRules.body,whole.stored] at stored'
      cases stored'
      have shown : Shown g acc word v.view (.mk none [] os ds [] none) :=
        ⟨a,whole.stored,whole.live,whole.«local»,props⟩
      have inside' : Submitted g d root v.view := ⟨_,reach,by simp [stored,get]⟩
      have kids := table.read _ (arrived table here reach)
      generalize d.children (.Level q) = cs at kids
      have reach' : ∀ q', a.parent = some q' → Reached d root (.Level q') := by
        intro q' eq
        refine edge_reached table here reach kids (e := bare (.Level q')) ?_
        cases kids with
        | level get' stored' _ _ =>
          rw [get] at get'
          cases get'
          rw [whole.stored] at stored'
          cases stored'
          simp [levelEdges,parents,eq]
      rw [chain_shape]
      refine Linked.enter ?_ shown inside'
      generalize a.parent = o at next up ih reach'
      cases next with
      | root =>
        cases up
        exact ⟨[],rfl,.nil,by simp⟩
      | level get stored' none' whole kind gets named void opens props top =>
        exact ih rfl (reach' _ rfl)
          (.level get stored' none' whole kind gets named void opens props top)

/-- A pair of occurrences that both trees really contain. -/
structure Fits (g : graph.Graph) (acc : List host.Access) (l : Admit.Labels)
    (keep : graph.Instance → Bool) (d : Network) (root : preflight.Part) (r : Job) (f : Frame)
    (j : Job) : Prop where
  pair : Pair g acc l keep (Submitted g d root) f j
  reached : Reached d root f.part
  mem : j ∈ CoreTree.jobs r

theorem both_sides {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop} {xs : List α}
    {ys : List β} (h : List.Forall₂ R xs ys) (one : ∀ x ∈ xs, P x) (two : ∀ y ∈ ys, Q y) :
    List.Forall₂ (fun x y => R x y ∧ P x ∧ Q y) xs ys := by
  induction h with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons ⟨first,one _ List.mem_cons_self,two _ List.mem_cons_self⟩
      (ih (fun x mem => one x (List.mem_cons_of_mem _ mem))
        fun y mem => two y (List.mem_cons_of_mem _ mem))

theorem terms_pair {n : graph.Node} {e : Expr} (view : View g acc word (.node n) (.expr e))
    {arcs : List Arc} (kids : Children g true (.Expr n) arcs) :
    List.Forall₂ (fun a x => Twin g acc word a.part x) arcs (CoreTree.terms e) := by
  cases kids with
  | @expr _ v xs get kids =>
    obtain ⟨v',get',term⟩ := node_view view
    clear view
    rw [get] at get'
    cases get'
    generalize v.term = t at term kids
    cases term with
    | number | text | bool | empty | read | parameter => cases kids; exact .nil
    | block body => exact .cons (.body body) .nil
    | capture rows => exact .cons (.rows rows) .nil
    | list rows => exact .cons (.rows rows) .nil
    | call head rows => exact .cons (.expr head) (.cons (.rows rows) .nil)
    | dot _ receiver other supply =>
      refine .cons (.expr receiver) (.cons (.expr other) ?_)
      cases supply with
      | absent => exact .nil
      | present rows => exact .cons (.rows rows) .nil
    | project head rows => exact .cons (.expr head) (.cons (.rows rows) .nil)
    | spread row | unary _ row => cases kids; exact .cons (.expr row) .nil
    | binary _ a b => cases kids; exact .cons (.expr a) (.cons (.expr b) .nil)
    | @comparison _ _ _ ls head chain =>
      cases chain with
      | @chain _ v _ get' links =>
        rw [Ownership.children,get'] at kids
        cases kids
        refine .cons (.expr head) ?_
        rw [List.map_map]
        clear get'
        generalize v.val = xs at links
        induction xs generalizing ls with
        | nil => cases links; exact .nil
        | cons x xs ih =>
          cases links with
          | links_cons _ row links => exact .cons (.expr row) (ih links)

theorem rows_pair {xs : List graph.Node} {es : List Expr}
    (view : View g acc l.word (.rows xs) (.rows es)) {p : Path} {c : List Algorithm}
    (link : Linked g acc l.word keep S p c) {t : Option graph.Name} {k : Ident}
    (named : Admit.label l t = k) :
    List.Forall₂ (Pair g acc l keep S) ((xs.map rowEdge).map fun e => ⟨e.part,p,t⟩)
      (es.map fun e => ⟨.expr e,c,k⟩) := by
  induction xs generalizing es with
  | nil => cases view; exact .nil
  | cons x xs ih =>
    cases view with
    | cons row rows => exact .cons (pair_of (e := rowEdge x) link named (.expr row)) (ih rows)

theorem below_fits (table : Table g d) (here : root ∈ d.nodes) {r : Job} {f : Frame} {j : Job}
    (fit : Fits g acc l keep d root r f j) {cs : List Frame} (b : Below g keep f cs) :
    List.Forall₂ (Fits g acc l keep d root r) cs (CoreTree.below j) := by
  have pairs : List.Forall₂ (Pair g acc l keep (Submitted g d root)) cs (CoreTree.below j) := by
    obtain ⟨⟨twin,around⟩,reached,_⟩ := fit
    obtain ⟨x,c,k⟩ := j
    cases b with
    | body get live kids named =>
      cases twin with
      | body view =>
        obtain ⟨link,title⟩ := around fun q => by simp
        exact body_pair view get kids named (link.enter (shown_body view) ⟨_,reached,rfl⟩) title
    | waiting get wait =>
      cases twin with
      | body view =>
        obtain ⟨x,get',live,_⟩ := parts view
        rw [HostRules.body,get'] at get
        cases get
        rw [live] at wait
        cases wait
    | level get stored' kids named up =>
      cases twin with
      | level view =>
        exact level_pair view get stored' kids named (around_linked table here up rfl reached view)
    | expr kids =>
      cases twin with
      | expr view =>
        obtain ⟨link,_⟩ := around fun q => by simp
        rw [below_plain,CoreTree.below]
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
          ((terms_pair view kids).imp fun e x h => pair_of link rfl h))
    | rows kids =>
      cases twin with
      | rows view =>
        obtain ⟨link,title⟩ := around fun q => by simp
        rw [below_plain,CoreTree.below]
        cases kids with
        | rows get =>
          cases view with
          | bundle get' rows =>
            rw [get] at get'
            cases get'
            exact rows_pair rows link title
    | head => cases twin; exact .nil
    | patterns => cases twin; exact .nil
  have near := HostRules.below_edge table (arrived table here fit.reached) b
  refine (both_sides pairs (P := fun c => Reached d root c.part)
    (Q := fun y => y ∈ CoreTree.jobs r) ?_ ?_).imp fun c y h => ⟨h.1,h.2.1,h.2.2⟩
  · intro c mem
    obtain ⟨e,edge,eq⟩ := near c mem
    exact .next fit.reached (List.mem_map.mpr ⟨e,edge,eq⟩)
  · exact fun y mem => CoreTree.jobs_below fit.mem mem

theorem fault_agrees (stock : Stock g keep (Submitted g d root)) (renders : Renders g acc l)
    {r : Job} (start : CoreTree.Good r r.chain) {f : Frame} {j : Job}
    (fit : Fits g acc l keep d root r f j) {out : Option admission.Verdict} (h : Fault g keep f out) :
    Agrees g l out (CoreTree.own (CoreTree.count r.item) j) := by
  obtain ⟨⟨twin,around⟩,reached,mem⟩ := fit
  obtain ⟨x,c,k⟩ := j
  obtain ⟨part,p,t⟩ := f
  cases h with
  | body get live broken =>
    cases twin with
    | body view =>
      obtain ⟨link,title⟩ := around fun q => by simp
      refine own_rules stock.names renders view title (fun out chain => ?_) broken
      rw [CoreTree.fuel start mem rfl]
      refine chain_stands stock ⟨⟨_,reached,rfl⟩,view,?_⟩ chain
      change Linked g acc l.word keep _ (outside g _ _) _
      rw [outside_shown (shown_body view),outer_view view]
      exact link
  | waiting get wait =>
    cases twin with
    | body view =>
      obtain ⟨x,get',live,_⟩ := parts view
      rw [HostRules.body,get'] at get
      cases get
      rw [live] at wait
      cases wait
  | other no =>
    cases twin with
    | body => exact (no _ rfl).elim
    | _ => rfl

/-- The stored judgment is the canonical validation of the same places. -/
theorem judges_follow (table : Table g d) (here : root ∈ d.nodes)
    (stock : Stock g keep (Submitted g d root)) (renders : Renders g acc l) {r : Job}
    (start : CoreTree.Good r r.chain) {fs : List Frame} {v : admission.Verdict}
    (h : Judges g keep fs v) :
    ∀ {js}, List.Forall₂ (Fits g acc l keep d root r) fs js →
      Admit.Follows l g v (CoreTree.each (CoreTree.check (CoreTree.count r.item)) js) := by
  induction h with
  | done => intro js all; cases all; trivial
  | fault broken =>
    intro js all
    cases all with
    | cons fit _ =>
      obtain ⟨r',w,rfl,means,eq⟩ := fault_agrees stock renders start fit broken
      rw [CoreTree.each,CoreTree.check_eq,eq]
      exact means
  | pass clean below' _ ih =>
    intro js all
    cases all with
    | cons fit rest =>
      have eq : CoreTree.own _ _ = .ok () := fault_agrees stock renders start fit clean
      rw [CoreTree.each,CoreTree.check_eq,eq,CoreTree.ok_then,←CoreTree.each_append]
      exact ih (List.rel_append (below_fits table here fit below') rest)

end RustM4.HostTree
