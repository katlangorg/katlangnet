import Proofs.M4.RoleHead

/-! D2 observes a different head on each side of an operation boundary.
This exercises the extracted lookups on a single equation with a stored
answer. The source pair in continuation.rs checks the caller. -/

namespace RustM4.Roles.Example

open Aeneas.Std katlang_kernel RustM2

private def single {α : Type} (x : α) : alloc.vec.Vec α :=
  .from [x] (by have := room;simp only [List.length_cons,List.length_nil];omega)

private def equation : signature.Equation := ⟨0#usize,0#usize,false,.new _⟩

private def answer : signature.Answer := ⟨1#usize,1#usize,none,true,true⟩

private def sample (earlier : Usize) : signature.Selection :=
  let keys : catalog.Catalog := ⟨.new _,.new _⟩
  let system : signature.System := ⟨single (single 0#usize),single equation,earlier,
    .new _,single (.Known (.Equation 0#usize)),single (.new _),single 0#usize,.new _⟩
  ⟨true,system,.new _,⟨keys,.new _⟩,⟨keys,.new _⟩,⟨keys,.new _⟩,
    .new _,single (some answer),.new _,single (some (0#usize,0#usize,0#usize)),
    0#usize,0#usize,none⟩

private theorem queried (i : Usize) :
    Head (sample i).system (sample i).answers.val 0#usize (some 1#usize)
      (if i.val ≤ 0 then some 0#usize else some 1#usize) := by
  apply Head.localHead (k := 0#usize) (e := equation) <;> rfl

theorem across_operations :
    signature.roles.Selection.early (sample 0#usize) 0#usize = .ok (some 0#usize) ∧
    signature.roles.Selection.early (sample 1#usize) 0#usize = .ok (some 1#usize) ∧
    ∀ i, signature.seal.Selection.contract (sample i) 0#usize = .ok (some 1#usize) := by
  exact ⟨(Head.read (s := sample 0#usize) (queried _)).2,
    (Head.read (s := sample 1#usize) (queried _)).2,
    fun i => (Head.read (s := sample i) (queried _)).1⟩

end RustM4.Roles.Example
