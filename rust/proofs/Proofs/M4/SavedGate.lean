import Proofs.M4.RowInputs
import Proofs.M4.RowPatterns

/-! Matching an actual row snapshot needs neither a decoding of the
expressions nor any assumption about the physical parent links. This
lemma establishes currency only. GateReport justifies the contents. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

theorem saved_gate {g : graph.Graph} {id : graph.Instance} {f : exposure.Flow}
    {e : exposure.Exposure} {r : exposure.rows.RowInputs}
    (rows : exposure.rows.Flow.row_inputs f g (some id) = .ok e.rows)
    (saved : e.rows = some r) :
    (∃ a, g.bodies.val[id.val]? = some a ∧ Current r id a) ∧
    exposure.rows.Exposure.gate e g id = .ok (.Before r.first) := by
  rw [saved] at rows
  obtain ⟨a,stored,inferred,requires⟩ := saved_head rows
  have now : Current r id a := by
    simp only [exposure.rows.Flow.row_inputs,body stored,inferred,bind_ok,requires,↓reduceIte] at rows
    obtain ⟨⟨_,_⟩,_,rows⟩ := returned rows
    obtain ⟨⟨_,_⟩,_,rows⟩ := returned rows
    obtain ⟨_,_,rows⟩ := returned rows
    obtain ⟨⟨names,first⟩,_,rows⟩ := returned rows
    have rest : Rest ⟨alloc.vec.Vec.deref a.properties,0⟩ a.properties.val := by simp [Rest]
    obtain ⟨ms,copy,same⟩ := snapshot rest (alloc.vec.Vec.new _) (by simp)
    simp only [uncurry_apply_pair,core.slice.Slice.iter,copy,bind_ok] at rows
    split at rows
    · cases Result.ok_injective rows
    cases Option.some.inj (Result.ok_injective rows)
    exact ⟨rfl,rfl,rfl,rfl,rfl,inferred,by simp [same]⟩
  obtain ⟨_,test,iff⟩ := check r stored
  rw [iff.mpr now] at test
  exact ⟨⟨a,stored,now⟩,by simp [exposure.rows.Exposure.gate,saved,test]⟩

end RustM4.Rows
