import Relations.M4.Events

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def firstTask (p : prelude.Prelude) (i : graph.Instance) (a : graph.Algorithm) : Jobs :=
  [.Enter ⟨i,p.owner,.Root,a.parameters⟩]

structure Initial (s : scope.Scopes) (g : graph.Graph) (p : prelude.Prelude)
    (base math : graph.Algorithm) : Prop where
  levels : ∃ l : scope.Level, ∃ u v,
    l.written.val = [] ∧ l.parent = none ∧ l.ingress = none ∧ l.occurrences.val = [] ∧
    l.children.val = [] ∧ s.levels.val =
      ((List.replicate g.bodies.val.length l).set p.owner.val
        {l with parent := none, ingress := some .Prelude, signature := 0#usize, written := u}).set
          p.math.val {l with parent := some p.owner, ingress := some .Math, signature := 0#usize, written := v}
  width : s.properties.entries.val.length ≤ base.properties.val.length + math.properties.val.length
  noInput : s.captures.entries.val.length = 0
  flags : s.indexed.val.length = g.patterns.val.length
  sites : s.sites.val = List.replicate g.nodes.val.length none
  order : s.order.val = []
  regions : s.regions.val = []
  unused : s.unused.val = []

def SafeGraph (g : graph.Graph) (p : prelude.Prelude) (i : graph.Instance)
    (a base math : graph.Algorithm) : Prop :=
  ∀ s, Initial s g p base math → Bounded g p s (firstTask p i a)

end RustM4.Ownership
