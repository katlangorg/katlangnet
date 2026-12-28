import Relations.M4.WrittenFields

/-! An address may be visited with both row weights. Both visits refer
to the same written slots. An authentic catalog gives every assigned
address exactly the fields of its owner under every extension of the
already assigned labels. -/

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel Structural

def description (g : graph.Graph) (a : Slice host.Access) (l : Labels)
    (tag index : Usize) : Tape :=
  if tag = 0#usize then
    ((g.nodes.val[index.val]?).map (fun n => term g l n.term)).getD ([],[])
  else if tag = 1#usize then
    ((g.rows.val[index.val]?).toList.flatMap (fun r => r.val.map (l 0#usize)),[])
  else if tag = 2#usize then
    ((g.patterns.val[index.val]?).map (fun ps => patternFields l ps.val)).getD ([],[])
  else if tag = 3#usize then
    ((g.bodies.val[index.val]?).toList.flatMap
      (fun b => b.properties.val.flatMap (declaration g a)),[])
  else
    ((g.bodies.val[index.val]?).toList.flatMap
      (fun b => b.arms.val.flatMap (arm g l)),[])

def Marked (s : admission.written.Shapes) (l : Labels) : Prop :=
  ∀ tag i x, Class s tag i x → l tag i = x

def Known (s : admission.written.Shapes) (tag i : Usize) : Prop :=
  ∃ x, Class s tag i x

def Described (g : graph.Graph) (a : Slice host.Access) (s : admission.written.Shapes)
    (tag i : Usize) (k : catalog.Key) :=
  ∀ l, Marked s l → fields k = description g a l tag i

def Authentic (g : graph.Graph) (a : Slice host.Access) (s : admission.written.Shapes) : Prop :=
  ∀ tag i x, Class s tag i x → ∃ k, Holds s tag i k x ∧ Described g a s tag i k

def AvailablePart (g : graph.Graph) (s : admission.written.Shapes) : Part → Prop
  | .Expr n => Known s 0#usize n
  | .Rows r _ => Known s 1#usize r
  | .Patterns p | .Head p => Known s 2#usize p
  | .Body i => Known s 3#usize i ∧
      (∀ b, g.bodies.val[i.val]? = some b → b.kind = .Family → Known s 4#usize i)
  | .Level _ => True

def Scheduled (g : graph.Graph) (s : admission.written.Shapes) (edges : List Arc) : Prop :=
  ∀ e ∈ edges, AvailablePart g s e.part

/-- Sufficient word-vector capacities. The metric charges four words
for a nested block, including its optional wiring, even for an unwired
block. A reference does not inline a child's payload. -/
def entryCost (a : Slice host.Access) (i : graph.Member) :=
  6 + (metadata (a.val[i.val]?)).length

structure Room (g : graph.Graph) (a : Slice host.Access) : Prop where
  declarations : ∀ b ∈ g.bodies.val, (b.properties.val.map (entryCost a)).sum ≤ Usize.max
  branches : ∀ b ∈ g.bodies.val, 5 * b.arms.val.length ≤ Usize.max
  patterns : ∀ p ∈ g.patterns.val, 2 * p.val.length ≤ Usize.max
  comparisons : ∀ x ∈ g.links.val, 2 + 2 * x.val.length ≤ Usize.max

end RustM4.Written.Keys
