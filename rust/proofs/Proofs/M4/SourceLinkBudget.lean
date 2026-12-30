import Proofs.M4.SourceMeterThreshold
import Proofs.M4.NativeCoordinates
import Proofs.M4.CallerTables

/-! The caller storage condition and the source-size meter charge
different things. A single supplied operation can have as many
parameters as the entire admission link allowance. This is a fact
about the input domain, independent of successful elaboration. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel HostRules

private theorem floor : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

theorem parameter_budget (n : Nat) (cap : n ≤ 134217728)
    {inputs : Option modules.source.Inputs} (blank : CallerTables.resources inputs = []) :
    ∃ (ops : Slice prelude.Operation) (op : prelude.Operation),
      ops.val = [op] ∧ op.parameters.val.length = n ∧
      op.name.val = [90#u16] ∧ (∀ p ∈ op.parameters.val, p.val = [120#u16]) ∧
      CallerTables.Fits ops inputs := by
  have room := floor
  let label := alloc.vec.Vec.from [90#u16] (by simp; omega)
  let x := alloc.vec.Vec.from [120#u16] (by simp; omega)
  let ps := alloc.vec.Vec.from (List.replicate n x) (by simp; omega)
  let op : prelude.Operation := ⟨label,ps⟩
  let ops := Slice.from [op] (by simp; omega)
  have one : ops.val = [op] := by simp [ops]
  have count : op.parameters.val.length = n := by simp [op,ps]
  have word : op.name.val = [90#u16] := by simp [op,label]
  have letters : ∀ p ∈ op.parameters.val, p.val = [120#u16] := by
    intro p mem
    have := (List.mem_replicate.mp (by simpa [op,ps] using mem :
      p ∈ List.replicate n x)).2
    simp [this,x]
  have size : (op.parameters.val.map (·.val.length)).sum = n := by
    have each : op.parameters.val.map (·.val.length) = List.replicate n 1 := by
      simp [op,ps,x]
    rw [each]
    have ones (j : Nat) : (List.replicate j 1).sum = j := by
      induction j with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ,ih,Nat.add_comm]
    exact ones n
  refine ⟨ops,op,one,count,word,letters,?_⟩
  simp only [CallerTables.Fits,one,blank,CallerTables.operationUnits,count,word,
    List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.sum_cons,
    List.sum_nil,size]
  omega

theorem operation_links {g : graph.Graph} {p : prelude.Prelude}
    {ops : Slice prelude.Operation} {op : prelude.Operation}
    (catalogue : SourceImage.Catalogue g p ops) (one : ops.val = [op]) :
    ∃ left right ps, g.patterns.val = left ++ ps :: right ∧
      ps.val.length = op.parameters.val.length ∧
      linkUnits g = g.members.val.length + g.nodes.val.length +
        (g.rows.val.map fun v => v.val.length).sum +
        (left.map fun v => v.val.length).sum + op.parameters.val.length +
        (right.map fun v => v.val.length).sum + (g.links.val.map fun v => v.val.length).sum := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,extra,_⟩ := catalogue
  rw [one,List.map_cons,List.map_nil] at extra
  cases extra with
  | cons offered _ =>
    obtain ⟨_,ps,_,_,_,_,_,_,_,_,_,_,read,_,raw,placed⟩ := offered.2
    have len : ps.val.length = op.parameters.val.length := by
      rw [placed.count,← raw.length_eq]
      simp [SourceImage.externalOp]
    obtain ⟨left,right,eq⟩ := List.append_of_mem (List.mem_of_getElem? read)
    refine ⟨left,right,ps,eq,len,?_⟩
    simp only [linkUnits,eq,List.map_append,List.map_cons,List.sum_append,List.sum_cons,len]
    omega

end RustM4.SourceAdmission
