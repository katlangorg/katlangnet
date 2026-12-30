import Proofs.M4.MeterLevel
import Proofs.M4.JournalOpening

/-! A list transfers its exact put reserve to the continuation.
Passing through a precedence level moves the producer to the front. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem list {out lines} (h : Start w p q)
    (step : expression.Parser.parse_expression p (.List out lines) = .ok q) :
    Issued p (.Expr (.List out lines)) q := by
  rw [expression.Parser.parse_expression] at step
  obtain ⟨m,first,last⟩ := returned step
  rw [Parser.expression] at first last
  obtain ⟨_,push,first⟩ := returned first
  cases Result.ok_injective first
  obtain ⟨_,top,last⟩ := returned last
  cases Result.ok_injective last
  rintro xs stack ⟨valid,i,owed,bound⟩
  refine ⟨_,Targets.pushed (Targets.pushed stack push) top,valid,i,?_,?_⟩
  · cases owed with
    | clear => exact .clear
    | due ordinary => exact .due ordinary
    | stop endOfInput => exact .stop endOfInput
  rw [cons _ _ _ rfl] at bound
  rw [cons _ _ _ rfl,cons _ _ _ rfl]
  simp only [dueFee,fee] at bound ⊢
  omega

theorem prefix_not (p : Parser) :
    Work p.tree p.stack 33 (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' charge_step storage_step

theorem prefix_moves {t} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (kind : t.kind = .KeywordNot)
    (step : expression.Parser.prefix_not p = .ok q) : clock p.input < clock q.input := by
  rw [expression.Parser.prefix_not] at step
  obtain ⟨⟨_,v⟩,take,step⟩ := returned step
  obtain ⟨_,first,last⟩ := returned step
  rw [queued last,queued first]
  exact advance ok current (by simp [kind]) take

theorem begin_expression {min} (h : Start w p q)
    (step : expression.Parser.begin_expression p min = .ok q) :
    Issued p (.Expr (.Expression min)) q := by
  rw [expression.Parser.begin_expression] at step
  obtain ⟨⟨b,m⟩,enter,step⟩ := returned step
  obtain ⟨cost,move,stopped⟩ := entered enter
  cases b
  · cases Result.ok_injective step
    exact h.stop rfl cost (by price_step) (stopped rfl)
  obtain ⟨u,first,step⟩ := returned step
  have before := cost.trans (expression first)
  split at step
  · obtain ⟨isNot,read,step⟩ := returned step
    cases isNot
    · exact h.pass before step rfl (by price_step) id id
    obtain ⟨t,current,kind⟩ := current_when read
    have stay : Tracked (stamp p.input) (stamp u.input) := by rw [queued first];exact move
    have lt := prefix_moves (stay.bound h.prior) current kind step
    exact paid ((monotone stay).trans_lt lt) rfl (before.trans (prefix_not _ _ step))
      (by price_step)
  exact h.pass before step rfl (by price_step) id id

end RustM4.ParserRoom.Meter
