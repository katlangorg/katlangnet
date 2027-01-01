import Proofs.M4.SourceCopyMarginSteady
import Proofs.M4.SourceCopyMarginJobs
import Proofs.M4.SourceCopyCosts
import Proofs.M4.SourceCopySpace
import Proofs.M4.ImportPrice

/-! Capacity after the copy of a selected clause. The loader that is
restored next needs room in every table of the enlarged program, in its
spellings and identities, and in its comparison links. The copy takes at
most the space of the catalog, and what was left beyond that is the
capacity of the loader. The margin is arbitrary and no later stage has to
succeed, so the bound also covers a load that fails half way. Renewal
can use `source_copy_capacity` with its own list of roots. -/

namespace RustM4.Configured.SourceCopyMargin

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk materialization.copy
open SourceImage (Imported.Capacity)

variable {g h : graph.Graph} {text : Slice materialization.Original}
  {roots : Slice graph.Instance} {c : Copies} {margin : Nat}

/-- Every return of a copy keeps the spellings, the patterns, the parent
levels and the next identity. A copied body repeats a written identity. -/
theorem source_copy_fixed (call : Copies.of g text roots = .ok (c,h)) :
    h.names = g.names ∧ h.patterns = g.patterns ∧ h.levels = g.levels ∧
      h.next_identity = g.next_identity :=
  have kept := source_copy_steady call
  ⟨kept.names,kept.patterns,kept.levels,kept.identity⟩

/-- The capacity of a loader covers the tables that a copy extends. -/
theorem capacity_room {n : Nat} (cap : Imported.Capacity g n) : Room g n :=
  have space := cap.graph.space
  ⟨(Nat.le_add_left _ _).trans space.nodes,space.nodes,space.bodies,space.rows,cap.links,
    space.members⟩

/-- Room in the tables that a copy extends is enough for a loader. The
other tables are as before and had at least as much room. -/
theorem room_capacity {n : Nat} (cap : Imported.Capacity g n) (le : margin ≤ n)
    (kept : Steady g h) (room : Room h margin) : Imported.Capacity h margin := by
  have prior := cap.graph.restrict le
  refine ⟨⟨by rw [kept.names]; exact prior.indexed,kept.counted prior.counted,?_⟩,room.links⟩
  exact ⟨by rw [kept.names]; exact prior.space.words,room.nodes,room.rows,
    by rw [kept.patterns]; exact prior.space.patterns,room.members,room.bodies,
    by rw [kept.identity]; exact prior.space.identities⟩

/-- A capacity that exceeds the space of the catalog by some margin pays
for the copy of any roots in its domain. The margin is the capacity of the
new graph, and the old graph is a prefix of it. -/
theorem source_copy_capacity (b : Catalog g text) (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (cap : Imported.Capacity g (b.space + margin)) :
    ∃ d k, Copies.of g text roots = .ok (d,k) ∧ Retained g k ∧
      Imported.Capacity k margin := by
  obtain ⟨plan,domain,le⟩ := b.budget
  obtain ⟨d,k,run,kept,room⟩ := source_copy_margin (margin := margin) plan
    (by rwa [domain]) space ((capacity_room cap).reduce (Nat.add_le_add_right le _))
  exact ⟨d,k,run,kept,
    room_capacity cap (Nat.le_add_left _ _) (source_copy_steady run) room⟩

/-- Materialization of a selected clause leaves the margin to the loader
that is restored afterwards. The space of the catalog also pays for the
handle of the one root. -/
theorem source_copied_capacity (a : Analysis)
    (b : Catalog a.program (alloc.vec.Vec.deref a.deferred.text))
    (priced : Priced a) (item : modules.source.PendingBody) (inside : item.body ∈ b.domain)
    (cap : Imported.Capacity a.program (b.space + margin)) :
    ∃ next z, materialization.copied a item = .ok (next,z) ∧
      Imported.Capacity z.program margin ∧ Priced z := by
  have some := List.length_pos_of_mem inside
  have room := cap.graph.space.bodies
  unfold Catalog.space at room
  obtain ⟨c,k,call,_,rest⟩ := source_copy_capacity (roots := one_root item.body) b
    (by
      intro i mem
      cases List.mem_singleton.mp mem
      exact inside)
    (by change _ + 1 ≤ _; omega) cap
  obtain ⟨next,z,run,same,_,_,later⟩ := priced.copied call
  exact ⟨next,z,run,by rw [same]; exact rest,later⟩

end RustM4.Configured.SourceCopyMargin
