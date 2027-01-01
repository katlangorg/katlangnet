import Proofs.M4.SourceGraphBounds
import Proofs.M4.SourceCopyMarginSteady

/-! Address space during copying. Charge the five growing tables using
the current task prefix. The remaining fields follow from the exact
frame of each extracted step. The loader reserve can therefore be used
after a copy even if it exceeds the space left by a uniform bound that
charges all writes against every table. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel Clauses.CopyWalk materialization.copy
open SourceCopyExtent SourceCopyMargin

variable {g h : graph.Graph} {p : budget.Policy} {text : Slice materialization.Original}
  {roots : Slice graph.Instance} {c : Copies} {v : Nat}

/-- Each intermediate graph still has the original spelling, identity
and pattern tables. Each property count is charged to a distinct body. -/
theorem source_copy_prefix (b : Catalog g text) (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (fits : Fits g p) (forest : Forest b) (chains : g.links.val.length ≤ g.nodes.val.length)
    (walk : Prefix g text roots h c v) :
    CopyPrefix g h ∧ Steady g h := by
  have fixed := source_copy_prefix_steady walk
  obtain ⟨limit,paid,once,sub,_,bodies,members,nodes,links,rows⟩ :=
    walk.extent b inside space (copy_room fits forest chains)
  have part := once.subperm sub
  have count := part.length_le
  have props : (paid.map b.properties).sum ≤ (b.domain.map b.properties).sum := by
    obtain ⟨_,perm,subset⟩ := part
    rw [← (perm.map b.properties).sum_eq]
    exact (subset.map b.properties).sum_le_sum fun _ _ => Nat.zero_le _
  obtain ⟨terms,algs,fields,_⟩ := forest
  exact ⟨⟨by omega,by omega,by omega,fixed.patterns,by omega,by omega,
    fixed.identity,fixed.names⟩,fixed⟩

/-- The first loop only looks at its root slice. The same charges
therefore cover any prefix, including one ending just after a repeated
root. Slots for repeated roots are reused. -/
theorem source_copy_seed (b : Catalog g text) (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (fits : Fits g p) (forest : Forest b) (chains : g.links.val.length ≤ g.nodes.val.length)
    {part : Slice graph.Instance} (short : part.val <+: roots.val) :
    ∃ z d k, Copies.new = .ok z ∧ Copies.of_loop0 ⟨part,0⟩ g z = .ok (k,d) ∧
      CopyPrefix g k ∧ Steady g k ∧
      k.bodies.val.length ≤ g.bodies.val.length + part.val.length ∧
      k.members = g.members := by
  obtain ⟨plan,domain,_⟩ := b.budget
  have within : part.val ⊆ b.domain := fun {_} m => inside (short.subset m)
  have size : g.bodies.val.length + part.val.length ≤ Usize.max :=
    (Nat.add_le_add_left short.length_le _).trans space
  obtain ⟨z,d,k,js,make,loop,step,subset,_,_⟩ := Clauses.copy_roots (roots := part)
    (fun i m => plan.read (.start g) i (by rw [domain]; exact within m)) size
  have walk : Prefix g text part k d 0 := .start make loop
  obtain ⟨keep,fixed⟩ := source_copy_prefix b within size fits forest chains walk
  refine ⟨z,d,k,make,loop,keep,fixed,?_,?_⟩
  · rw [step.size]
    exact Nat.add_le_add_left subset.length_le _
  rw [step.frame]

/-- On the real call the source guard pays for the copy and leaves
space for every remaining load, including the last failing request. -/
theorem source_copy_to_load (b : Catalog g text) (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (fits : Fits g p) (forest : Forest b) (chains : g.links.val.length ≤ g.nodes.val.length)
    (issued : g.next_identity.val ≤ 2 * g.bodies.val.length)
    {used extra sent more headers payload : Nat}
    (words : g.names.words.val.length ≤ headers + 512 + price used sent)
    (lengths : used + extra ≤ 8388608) (count : sent + more ≤ 256)
    (caller : (16 * headers + 2 * payload : Nat) ≤ Usize.max) :
    ∃ d k, Copies.of g text roots = .ok (d,k) ∧ CopyPrefix g k ∧ Steady g k ∧
      Lowering.Space k (price extra more + 1) ∧
      k.links.val.length + (price extra more + 1) ≤ Usize.max := by
  obtain ⟨d,k,_,run,walk,_⟩ :=
    source_copy_visits b inside space (copy_room fits forest chains)
  obtain ⟨part,kept⟩ := source_copy_prefix b inside space fits forest chains walk
  exact ⟨d,k,run,part,kept,copy_load_space fits part chains issued words lengths count caller⟩

/-- The selected clause has one root. No extra bound on the number
of body slots or on the initial stack is needed for this call. -/
theorem source_single_space (fits : Fits g p) :
    g.bodies.val.length + 1 ≤ Usize.max := by
  have := (sizes fits).1
  unfold Host.Storage.cells at this
  have platform := RustM3.Driver.platform
  omega

end RustM4.Configured.SourceGraphRoom
