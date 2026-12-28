import Proofs.M4.Views
import Proofs.M4.Shared

/-! No caller of the public builder can submit a forged host token,
a nonempty owning body for a parent, or a token on an activated level.
The result holds for *every* attempted parent list, not just for a
specific traversal order. The original operands of the two checks are
the adapted graph: the identification step preserves it. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2

theorem cleanLevels {g : graph.Graph} (encoding : Encoding g.levels.val)
    (views : Ownerless g) (zero : g.rows.val[0]?.map (·.val) = some []) : Clean g := by
  intro p b h
  rw [admission.provenance.invalid] at h
  obtain ⟨l,read,h⟩ := returned h
  have activation := (uniqueToken encoding read).2
  obtain ⟨a,get,arms,out⟩ := views l (by
    simp only [graph.Graph.level,fetch,deref_val,bind_ok] at read
    cases level : g.levels.val[p.val]? with
    | none => simp [level] at read
    | some row =>
      rw [level] at read
      cases Result.ok_injective read
      exact List.mem_of_getElem? level)
  obtain ⟨empty,stored,nil⟩ := Option.map_eq_some_iff.mp zero
  have values : graph.Graph.bundle_items g a.output = .ok (alloc.vec.Vec.deref empty) := by
    simp [graph.Graph.bundle_items,out,fetch,stored]
  have noArms : alloc.vec.Vec.is_empty a.arms = .ok true := by
    simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,arms]
  simp [(Admit.body_iff _ _ _).mpr get,core.option.Option.is_some,activation,
    values,nil,noArms] at h
  exact h

theorem public_provenance {s levels} (built : Built s levels) {e out}
    (result : host.submit s e = .ok out) :
    Ownerless out.program ∧ ∀ ps,
      (∀ b, admission.provenance.incoming out.program ps = .ok b → b = false) ∧
      admission.provenance.identify out.program ps = .ok out.program ∧
      ∀ v, admission.provenance.verify out.program ps = .ok v → v = none := by
  obtain ⟨assigned,_,maps,_⟩ := (submit_iff built _ _).mp result
  obtain ⟨views,rows⟩ := view built.valid.1 assigned
  have zero : out.program.rows.val[0]?.map (·.val) = some [] := by
    rw [rows]
    exact congrArg Prod.snd built.ready.1
  have clean := cleanLevels maps.2 views zero
  exact ⟨views,fun ps => ⟨fun _ h => quietPublic maps.2 h,
    identified maps.2 ps,fun _ h => (verify_result maps.2 h).2 clean⟩⟩

end RustM4.Host
