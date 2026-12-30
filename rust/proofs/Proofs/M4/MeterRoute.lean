import Proofs.M4.MeterCredit
import Proofs.M4.JournalTrace
import Proofs.M4.UseBudget

/-! Relate the storage calculation to every parser return, including
a stop with unfinished actions. The final bound leaves the required
room for the prelude and separately bounded caller tables. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Lowering

def Actions : Prop :=
  ∀ {w : Driver.SourceFile} {p q : Parser} {x}, Start w p q →
    Machine.dispatch w.text p x = .ok q → Issued p x q

theorem initial (w : Driver.SourceFile) : Funded w.initial.input w.initial.tree [Machine.start] := by
  rw [w.start.allocated]
  refine ⟨⟨?_,?_⟩,0,.clear,?_⟩
  · simp [Ranked,Machine.root,Machine.setup,Machine.rootTree,Machine.output,
      Machine.blank,Arena.addBody,alloc.vec.Vec.new]
  · simp [Protected,keys,key,Machine.start,Machine.root,Machine.setup,Machine.rootTree,
      Machine.output,Machine.blank,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  change 7 ≤ 380 * clock w.initial.input + 8 + 0
  omega

theorem start_tape (w : Driver.SourceFile) : Journal.OnTape w (stamp w.initial.input) := by
  refine ⟨rfl,?_⟩
  rw [w.start.first]
  exact Nat.zero_le _

theorem ledger (actions : Actions) (path : Reached w p) :
    ∃ xs, Machine.Pending p.stack xs ∧ Funded p.input p.tree xs := by
  induction path with
  | start => exact ⟨_,w.start.frames,initial w⟩
  | @next m act s y seen live pop step ih =>
    obtain ⟨xs,stack,ok⟩ := ih
    cases xs with
    | nil => rw [Machine.done stack] at pop;cases Result.ok_injective pop
    | cons x ys =>
      obtain ⟨after,get,next⟩ := Machine.pop stack
      have pair := Result.ok_injective (get.symm.trans pop)
      have same : x = act := Option.some.inj (congrArg Prod.fst pair)
      have stackEq : after = s := congrArg Prod.snd pair
      subst x after
      have tape := (Journal.history seen).bound (start_tape w)
      exact actions (p := { m with stack := s }) ⟨tape,live,Journal.travel step⟩ step ys next ok

theorem reached_footprint (actions : Actions) (path : Reached w p) :
    footprint p.tree ≤ 380 * w.text.val.length + 296 := by
  obtain ⟨xs,_,_,i,credit,spent⟩ := ledger actions path
  have cap := length_bound ((Journal.history path).bound (start_tape w))
  have high := credit.high
  unfold total load at spent
  omega

theorem reached_narrow (actions : Actions) (path : Reached w p) :
    cells p.tree ≤ 380 * w.text.val.length + 296 :=
  (Nat.le_add_right _ _).trans (reached_footprint actions path)

theorem reached_length (actions : Actions) (path : Reached w p) :
    cells p.tree ≤ 700 * w.text.val.length + 296 := by
  have := reached_narrow actions path
  omega

theorem reached (actions : Actions) (path : Reached w p) : cells p.tree ≤ 2936013796 := by
  have cap := reached_length actions path
  have bound := w.start.bound
  omega

theorem allocated (actions : Actions) {t : Units} {cap profile d}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d) :
    allocationCount d ≤ 2936013796 := by
  obtain ⟨s,m,ds,start,boot⟩ := Grammar.beginFile le cap profile
  let w : Driver.SourceFile := ⟨t,cap,profile,s,m,ds,start⟩
  have complete := boot.symm.trans read
  have call := complete
  rw [Parser.complete] at call
  obtain ⟨z,drive,_⟩ := returned call
  obtain ⟨q,seen,_,tree,_⟩ := Journal.final_state w drive
  apply (covers read).trans
  rw [arena drive complete,←tree]
  exact reached actions seen

theorem storage (actions : Actions) : Completion.ParserStorage := by
  rw [Uses.storage]
  intro t cap profile d le read _
  have bound := allocated actions le read
  have room := Driver.platform
  omega

private theorem fits {a b : Nat} (small : a ≤ 2936013796) (high : 4294967295 ≤ b) :
    4 * (a + 360) ≤ 3 * b := by
  exact (Nat.mul_le_mul_left 4 (Nat.add_le_add_right small 360)).trans
    ((by decide : 4 * (2936013796 + 360) ≤ 3 * 4294967295).trans (Nat.mul_le_mul_left 3 high))

theorem room (actions : Actions) {t : Units} {cap profile d}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d) :
    4 * (allocationCount d + 360) ≤ 3 * Usize.max := by
  have bound := allocated actions le read
  exact fits bound Driver.platform

end RustM4.ParserRoom.Meter
