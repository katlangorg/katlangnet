import Proofs.M4.SourceSchedulePrefix
import Proofs.M4.SourceScheduleWrapper

/-! The structural and declaration prefixes of root admission reduce
to graph storage and the validator after both declaration checks.
These obligations only arise for eligible roots. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM3.Projection SourceAdmission Host.Storage Clauses

def AdmissionSpace : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → Eligible a →
    ∀ id, a.root = some id → a.program.nodes.val.length < Usize.max ∧
      ∀ ns : alloc.vec.Vec graph.Expression,
        ns.val = a.program.nodes.val ++ [⟨.Block id,none,none⟩] →
          let g := {a.program with nodes := ns}
          Remaining g ∧ Written.Keys.Room g empty_access ∧ 2 * cells g ≤ Usize.max

def Validators : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → Eligible a →
    ∀ id, a.root = some id → ∀ ns : alloc.vec.Vec graph.Expression,
      ns.val = a.program.nodes.val ++ [⟨.Block id,none,none⟩] →
        let g := {a.program with nodes := ns}
        Remaining g → 2 * cells g ≤ Usize.max →
          Later g (alloc.vec.Vec.len a.program.nodes)

theorem checks_of_storage (space : AdmissionSpace) (validate : Validators) :
    Schedule.Checks := by
  intro l input a pass yes id root
  obtain ⟨small,storage⟩ := space l input a pass yes id root
  obtain ⟨ns,add,eq⟩ := RustM2.push a.program.nodes ⟨.Block id,none,none⟩ small
  let i := alloc.vec.Vec.len a.program.nodes
  let g := {a.program with nodes := ns}
  obtain ⟨rest,keys,limit⟩ := storage ns eq
  obtain ⟨listed,once,ready⟩ := prepared input pass yes root ns g rfl rest
  have last : i.val + 1 = g.nodes.val.length := by simp [i,g,eq]
  obtain ⟨v,run⟩ := inspected listed once ready last rest keys limit
    (validate l input a pass yes id root ns eq rest limit)
  refine ⟨v,g,?_⟩
  unfold admission.check_root graph.Graph.expression
  simp only [add,bind_ok,lift,uncurry_apply_pair]
  exact run

end RustM4.Configured.Schedule
