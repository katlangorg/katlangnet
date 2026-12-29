import Proofs.M4.MeterAtom
import Proofs.M4.UseTail
import Proofs.M4.BlockLevel

/-! An atom that spends credit for a missing separator must
consume the starter. A failed depth check stops the driver. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

private theorem new_item {into} (step : patterns.Parser.pattern_item p into = .ok q)
    (prior : Machine.Pending p.stack xs) :
    Machine.Pending q.stack (.Pattern (.Atom into) :: .Pattern (.More into) :: xs) := by
  rw [patterns.Parser.pattern_item,patterns.Parser.schedule_pattern] at step
  obtain ⟨m,first,step⟩ := returned step
  obtain ⟨_,push,first⟩ := returned first
  cases Result.ok_injective first
  rw [patterns.Parser.schedule_pattern] at step
  obtain ⟨_,other,step⟩ := returned step
  cases Result.ok_injective step
  exact Targets.pushed (Targets.pushed prior push) other

private theorem next_item {t into} (h : Start w p q)
    (current : reader.Reader.current p.input = .ok t)
    (yes : patterns.starts t.kind = .ok true)
    (step : patterns.Parser.pattern_item { p with input := r } into = .ok q) :
    Issued p (.Pattern (.More into)) q := by
  have work := pattern_item _ _ _ step
  by_cases lt : clock p.input < clock q.input
  · exact paid lt rfl work (by price_step)
  have equal := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  intro xs prior
  refine h.borrow rfl id work (by price_step) ?_ xs prior
  intro ys stack
  rw [Uses.one_stack stack (new_item step prior)]
  exact .due (show Binder q.input from ⟨t,still h.track equal current,yes⟩)

private theorem full_atom {r s text into} (h : Start w p q)
    (entry : reader.Reader.enter p.input 1#usize = .ok (true,r))
    (push : parser.Stack.push p.stack .Exit = .ok s)
    (step : patterns.Parser.atom { p with input := r, stack := s } text into = .ok q) :
    Issued p (.Pattern (.Atom into)) q := by
  let m := { p with input := r, stack := s }
  have before := Flow.plan p.tree push rfl
  by_cases lt : clock p.input < clock q.input
  · exact paid lt rfl (before.trans (atom_cost m text into _ step)) (by price_step)
  have move : Tracked (stamp p.input) (stamp r) := Journal.enter _ _ _ entry
  have a := monotone move
  have b : clock r ≤ clock q.input := monotone (Journal.atom m text into q step)
  obtain ⟨cost,no⟩ := unmoved_atom (p := m) (move.bound h.prior) step
    (show clock q.input ≤ clock r by omega)
  refine h.closed rfl ?_ (before.trans cost) (by price_step)
  rintro ⟨t,read,yes⟩
  exact no ⟨t,still move (show clock r = clock p.input by omega) read,yes⟩

private theorem metered {into pos start} {m : Result Parser} (h : Start w p q)
    (run : m = .ok q) (cost : Work p.tree p.stack 0 m) :
    Issued p (.Pattern (.Meta into pos start)) q :=
  h.closed rfl id (cost _ run) (by price_step)

theorem parse_pattern {text task} (h : Start w p q)
    (run : patterns.Parser.parse_pattern p text task = .ok q) :
    Issued p (.Pattern task) q := by
  rw [patterns.Parser.parse_pattern.eq_def] at run
  cases task with
  | Meta into pos start =>
    apply metered h run
    repeat' charge_step storage_step
  | Close into items start errors => exact h.closed rfl id (close_pattern _ _ _ _ _ _ run) (by price_step)
  | Atom into =>
    obtain ⟨⟨b,r⟩,entry,run⟩ := returned run
    cases b
    · cases Result.ok_injective run
      exact h.stop rfl (.refl _ _) (by price_step) (Blocks.Expr.rejected entry)
    obtain ⟨s,push,run⟩ := returned run
    exact full_atom h entry push run
  | More into =>
    obtain ⟨t,read,run⟩ := returned run
    obtain ⟨b,comma,run⟩ := returned run
    cases b
    · obtain ⟨line,_,run⟩ := returned run
      cases line
      · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by price_step)
      obtain ⟨starter,yes,run⟩ := returned run
      cases starter
      · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by price_step)
      obtain ⟨star,_,run⟩ := returned run
      cases star
      · obtain ⟨_,_,run⟩ := returned run
        exact next_item h read yes run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨unary,_,run⟩ := returned run
      cases unary
      · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by price_step)
      obtain ⟨_,_,run⟩ := returned run
      exact next_item h read yes run
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    have lt := advance h.prior read (by simp [token_is comma]) take
    have le : clock r ≤ clock q.input :=
      monotone (Journal.pattern_item { p with input := r } into q run)
    exact paid (lt.trans_le le) rfl (pattern_item { p with input := r } into _ run) (by price_step)

end RustM4.ParserRoom.Meter
