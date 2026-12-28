import Relations.M4.Children

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def lexical (p : prelude.Prelude) (e : scope.Entry) (a : graph.Algorithm) : graph.Instance :=
  if a.module.isSome then p.owner else e.parent

def container (s : scope.Scopes) (e : scope.Entry) : graph.Instance :=
  match e.ingress with
  | .Arm family _ => family
  | .Inline n => match s.sites.val[n.val]?.join with
    | none => e.parent
    | some site => site.owner
  | _ => e.parent

def ordinal (s : scope.Scopes) (a : graph.Algorithm) (outer : scope.Level) : Nat :=
  if a.pending then s.regions.val.length + 1
  else if a.module.isSome then 0 else outer.region.val

/-- Earlier levels belong to the enclosing compilation. A loaded module
starts an independent chain even when registered inside an old level. -/
def inherited (earlier : Usize) (a : graph.Algorithm) (outer : scope.Level) : Bool :=
  if a.module.isSome then false
  else if outer.serial ≠ 0#usize ∧ outer.serial ≤ earlier then true else outer.judged

def layer (l : scope.Level) (e : scope.Entry) (a : graph.Algorithm) (p : prelude.Prelude)
    (rs : alloc.vec.Vec scope.Row) (region earlier : Usize) (outer : scope.Level)
    (order : alloc.vec.Vec graph.Instance) : scope.Level :=
  {l with
    parent := some (lexical p e a)
    ingress := some e.ingress
    signature := e.signature
    written := rs
    region := region
    serial := core.num.Usize.saturating_add earlier (alloc.vec.Vec.len order)
    judged := inherited earlier a outer}

def adopted (g : graph.Graph) (e : scope.Entry)
    (rows : List scope.Row) (a : graph.Algorithm) (work : List scope.Task) : Prop :=
  match a.kind with
  | .Family => BranchTasks e.body e.parent a.arms.val work
  | _ => ∃ targets, containsRows g a.opens targets ∧
      work = orderTasks g e.body targets a.properties.val rows

structure Enrolled (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes)
    (e : scope.Entry) (a : graph.Algorithm) (l outer : scope.Level)
    (t : scope.Scopes) (tasks : List scope.Task) : Prop where
  order : t.order.val = s.order.val ++ [e.body]
  sites : t.sites = s.sites
  regions : t.regions.val = if a.pending then s.regions.val ++ [e.body] else s.regions.val
  unchanged : t.inferred = s.inferred
  declarations : Extends s.properties t.properties e.body (membersOf g a)
  signatures : t.indexed.val = s.indexed.val.set e.signature.val true
  directory : Directory g t
  width : t.properties.entries.val.length ≤ s.properties.entries.val.length + a.properties.val.length
  unused : t.unused.val = if a.pending then s.unused.val ++ [true] else s.unused.val
  captures : ∃ ps, NamesAt g e.signature ps ∧
    t.captures.entries.val.length ≤ s.captures.entries.val.length + ps.length
  history : t.earlier = s.earlier ∧ t.start = s.start
  placed : ∃ v, ∃ k : Usize, ∃ cs : alloc.vec.Vec graph.Instance, k.val = ordinal s a outer ∧ cs.val = outer.children.val ++ [e.body] ∧
    t.levels.val = (s.levels.val.set e.body.val (layer l e a p v k s.earlier outer t.order)).set (container s e).val
      {outer with children := cs} ∧ Written g e.body v.val ∧ adopted g e v.val a tasks

structure Fresh (g : graph.Graph) (s : scope.Scopes) (e : scope.Entry)
    (a : graph.Algorithm) (l outer : scope.Level) (ts : List scope.Task) : Prop where
  level : s.levels.val[e.body.val]? = some l
  unset : l.ingress = none
  clear : l.written.val = []
  ancestor : s.levels.val[(container s e).val]? = some outer
  separate : e.body ≠ container s e
  body : g.bodies.val[e.body.val]? = some a
  capacity : s.properties.entries.val.length + a.properties.val.length ≤ Usize.max
  bound : e.signature.val < s.indexed.val.length
  order : s.order.val.length < Usize.max
  regions : s.regions.val.length < Usize.max
  unused : s.unused.val.length < Usize.max
  children : outer.children.val.length < Usize.max
  slots : ∃ ps, NamesAt g e.signature ps ∧ ps.length < Usize.max ∧
    s.captures.entries.val.length + ps.length ≤ Usize.max
  rows : ∃ xs costs, containsRows g a.output xs ∧
    List.Forall₂ (HolderCost g) a.properties.val costs ∧ xs.length + costs.sum ≤ Usize.max
  tasks : match a.kind with
    | .Family => ts.length + a.arms.val.length ≤ Usize.max
    | _ => ∃ targets, containsRows g a.opens targets ∧ ∀ rows, Written g e.body rows →
        ts.length + rows.length + a.properties.val.length + targets.length ≤ Usize.max

end RustM4.Ownership
