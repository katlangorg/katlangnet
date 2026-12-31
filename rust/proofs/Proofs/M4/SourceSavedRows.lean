import Proofs.M4.SourceParserTail

/-! Inspect the logical tail after one pop. The open lists are
reserved by the meter, the assignment and bracket rows by the
extent proof, and the property and clause callbacks by the block
proof. A fresh argument bundle cannot replace any of those rows. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceFormJobs

variable {w : Driver.SourceFile} {p : Parser} {s : katlang_kernel.parser.Stack}
  {x : Action} {xs : List Action} {a b : raw.Tree}

private theorem before_pop
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (pending : Machine.Pending s xs) {ys} (stack : Machine.Pending p.stack ys) :
    ys = x :: xs := by
  cases ys with
  | nil => rw [Machine.done stack] at pop; cases Result.ok_injective pop
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop stack
    cases Result.ok_injective (get.symm.trans pop)
    rw [Uses.one_stack next pending]

private theorem held_before (lists : a.bundles.val <+: b.bundles.val) (links : b.links = a.links)
    (extent : Extent.Slot a x)
    (target : ∀ i ∈ Meter.key x, i < a.bundles.val.length)
    (slot : ∀ i ∈ Blocks.reserved a x, Blocks.Bound a i) :
    held b x = held a x := by
  have fresh {i : raw.Bundle} (k : i.val ∈ Blocks.reserved a x) : rows b i = rows a i := by
    obtain ⟨_,get,_⟩ := slot _ k
    exact stored_rows lists (List.getElem?_eq_some_iff.mp get).choose
  cases x with
  | Expr e =>
    cases e with
    | Body how => cases how <;> rfl
    | Compare _ c => cases c <;> simp only [held,comparison,uses,links]
    | Brackets => simp only [held,stored_rows lists extent]
    | _ => rfl
  | Body d =>
    cases d with
    | Property | Clause => exact fresh List.mem_cons_self
    | Assignment => exact stored_rows lists extent
    | Target | More => exact stored_rows lists (target _ List.mem_cons_self)
    | _ => rfl
  | _ => rfl

theorem saved_before (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (pending : Machine.Pending s xs)
    (lists : p.tree.bundles.val <+: b.bundles.val) (links : b.links = p.tree.links) :
    saved b xs = saved p.tree xs := by
  obtain ⟨_,_,stack,⟨valid,_,ok,_⟩,_⟩ := Extent.reached seen
  obtain ⟨_,_,other,blocks,_⟩ := Blocks.reached seen
  rw [before_pop pop pending stack] at valid ok
  rw [before_pop pop pending other] at blocks
  have one : ∀ z ∈ xs, held b z = held p.tree z := by
    intro z mem
    have inStack := List.mem_cons_of_mem x mem
    apply held_before lists links (valid z inStack)
    · exact fun _ h => ok.held.2.1 _ (List.mem_flatMap.mpr ⟨_,inStack,h⟩)
    exact fun _ h => blocks.stored _ (List.mem_flatMap.mpr ⟨_,inStack,h⟩)
  have keep : ∀ ys : List Action, (∀ z ∈ ys, held b z = held p.tree z) →
      ys.flatMap (held b) = ys.flatMap (held p.tree) := by
    intro ys same
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.flatMap_cons,same y List.mem_cons_self,
        ih (fun z h => same z (List.mem_cons_of_mem _ h))]
  rw [saved,keep xs one]
  rfl

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
