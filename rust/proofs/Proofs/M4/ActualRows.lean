import Proofs.M4.MinimumRow
import Proofs.M4.RowRetention
import Relations.M4.Completion
import Proofs.M4.SourceGate
import Proofs.M4.RowInputs

/-! Read back a certificate that the real exposure pass returned.
Its first occupied position and the length of the actual output
require no decoding or physical-forest premise. The semantic grounds
for a name in a cell remain a separate question. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

private theorem current {f g id r}
    (call : exposure.rows.Flow.row_inputs f g (some id) = .ok (some r)) :
    ∃ b, g.bodies.val[id.val]? = some b ∧ Current r id b ∧
      r.names.val.length = f.row_slots.val.length ∧ r.first.val < r.names.val.length ∧
      ∃ ns, First (r.names.val.map (·.val)) r.first.val ns := by
  rw [exposure.rows.Flow.row_inputs] at call
  obtain ⟨b,read,call⟩ := returned call
  refine ⟨b,(Admit.body_iff ..).mp read,?_⟩
  have inferred : b.kind = .Inferred := by
    cases kind : b.kind <;> simp [kind] at call ⊢
  simp only [inferred,bind_ok,↓reduceIte] at call
  obtain ⟨required,_,call⟩ := returned call
  cases required
  · cases Result.ok_injective call
  simp only [↓reduceIte] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨names,first⟩,transposed,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call
  rename_i inside
  have lt : first.val < names.val.length := by simpa [UScalar.le_equiv] using inside
  obtain ⟨length,early⟩ := minimum_row transposed lt
  have rest : Rest ⟨alloc.vec.Vec.deref b.properties,0⟩ b.properties.val := by simp [Rest]
  obtain ⟨m,save,eq⟩ := snapshot rest (alloc.vec.Vec.new _) (by simp)
  simp only [core.slice.Slice.iter,bind_ok,save] at call
  cases Option.some.inj (Result.ok_injective call)
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,inferred,by simp [eq]⟩,by simpa using length,lt,early⟩

theorem saved : Completion.SavedRows := by
  intro t cap profile ops policy inputs a v r run verdict present
  obtain ⟨_,id,_,b,_,_,doc,_,_,ok,pub,root,entry,head,derive,checked⟩ :=
    Access.source_entry run verdict
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  obtain ⟨_,proof⟩ := Access.derived derive full
  obtain ⟨_,_,_,created,collected,solved,_,rows,_,clock⟩ := proof.actual
  rw [present] at rows
  obtain ⟨body,stored,now,count,lt,ns,first⟩ := current rows
  obtain ⟨xs,get,positions,_⟩ := Access.Root.row_positions head.toStarts created collected solved
    (by rw [clock];exact proof.clear) stored now.2.2.2.2.2.1
  have length := positions.length_eq.trans count.symm
  obtain ⟨_,same,equal⟩ := Access.admission_gate checked
  have bodies : a.program.bodies = b.program.bodies := by rw [same]
  have bundles : a.program.rows = b.program.rows := by rw [same]
  refine ⟨id,body,entry,doc,by rw [bodies]; exact stored,now,lt,?_,xs,ns,
    by rw [bundles]; exact get,length,first,?_⟩
  · rw [equal]
    obtain ⟨bit,actual,test⟩ := check r stored
    have yes := test.mpr now
    rw [yes] at actual
    simp [exposure.rows.Exposure.gate,present,actual]
  intro spell wired size
  have number : (written r spell).length = wired.output.length := by
    simp [written,size,length]
  have found : KatLang.RootRowInputs.firstRequiring? (written r spell) =
      some (r.first.val,ns.map spell) := by
    simpa [KatLang.RootRowInputs.firstRequiring?] using
      first_at (first_written r spell first) 0
  simp [KatLang.rootRowGate?,number,found]

end RustM4.Rows
