import Relations.M4.Directory

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def vacant : scope.Level :=
  ⟨0#usize,false,false,false,true,false,none,none,0#usize,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize⟩

def HeadWidth (g : graph.Graph) (id : graph.Instance) (size : Nat) : Prop :=
  ∃ a ps, g.bodies.val[id.val]? = some a ∧ NamesAt g a.parameters ps ∧
    ps.length = size ∧ size < Usize.max

structure Reindexed (g : graph.Graph) (s t : scope.Scopes) (ids : List graph.Instance) : Prop where
  fixed : t = {s with indexed := t.indexed, captures := t.captures}
  directory : Directory g t
  original : ∀ i : graph.Patterns, s.indexed.val[i.val]? = some true →
    t.indexed.val[i.val]? = some true
  current : ∀ (i : graph.Instance) (a : graph.Algorithm), i ∈ ids →
    g.bodies.val[i.val]? = some a → t.indexed.val[a.parameters.val]? = some true

/-- A newly discovered body or site gets a vacant cell. Existing cells
retain their positions when the completed heads are indexed. -/
structure Updated (g : graph.Graph) (s t : scope.Scopes) (ids : List graph.Instance) : Prop where
  levels : t.levels.val = s.levels.val ++
    List.replicate (g.bodies.val.length - s.levels.val.length) vacant
  sites : t.sites.val = s.sites.val ++ List.replicate (g.nodes.val.length - s.sites.val.length) none
  index : Reindexed g {s with levels := t.levels, sites := t.sites} t ids

def chosenHead (l : scope.Level) (a : graph.Algorithm) : graph.Patterns :=
  match l.ingress with
  | some (.Arm _ _) => l.signature
  | _ => a.parameters

def AllArms (s : scope.Scopes) : Prop :=
  ∀ (i : graph.Instance) (l : scope.Level), s.levels.val[i.val]? = some l →
    ∀ f k, l.ingress = some (.Arm f k) → s.indexed.val[l.signature.val]? = some true

end RustM4.Ownership
