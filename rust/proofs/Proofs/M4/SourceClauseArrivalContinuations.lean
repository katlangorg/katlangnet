import Proofs.M4.SourceClauseArrivalTemporary

/-! Only More writes an expression to a list. A quoted target writes to
a temporary singleton and the ordinary target schedules an expression. -/

namespace RustM4.Configured.SourceClauseArrival.Buffers

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList (fields stored buffers Owned Spare Fresh Rests State Outputs Based encloses
  Ready plain done refused then_known then_skip then_scope then_drop)
open ParserRoom.Meter (width reserve)

variable {u : Nat} {a : raw.Tree} {p : Parser} {hs ks : List raw.Bundle} {xs : List Action}

run_cmd do
  Lean.Elab.Command.liftCoreM do
    checkRule 64 (Lean.mkPrivateNameCore `Proofs.M4.SourceOwnedList
      `RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList.row)

private theorem more {out lines} (h : Held u p.tree p.stack ks xs)
    (below : Rests p.tree (.Expr (.More out lines)) xs) :
    Leaves (u + 1) ks (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  refine then_skip fun _ => then_known (Q := fun t => Held (u+1) t p.stack ks xs ∧
    SourceOwnedList.Edit p.tree t) (fun _ call => ⟨h.write call,SourceOwnedList.put _ call⟩)
    fun t ⟨h,step⟩ => ?_
  replace below : Rests t (.Expr (.List out lines)) xs := below.edit step
  repeat' first
    | with_reducible exact done ⟨_,h⟩
    | with_reducible exact Buffers.last (expr h rfl rfl below)
    | with_reducible refine then_drop fun _ _ => ?_
    | with_reducible refine then_skip fun _ => ?_
    | split

theorem expressions {step} (own : Owned p.tree hs (.Expr step :: xs))
    (rest : Machine.Pending p.stack xs) (cap : bill p.tree hs (.Expr step :: xs) ≤ u) :
    Leaves (u + Gauge.added (.Expr step)) hs (expression.Parser.parse_expression p step) := by
  obtain ⟨below,next⟩ := own.next
  rw [held_first] at cap
  have h : Held u p.tree p.stack _ xs := ⟨rest,next,cap⟩
  rw [expression.Parser.parse_expression.eq_def]
  cases step with
  | List => exact then_known (expr h rfl rfl below) fun _ h => Buffers.last (expr h rfl rfl trivial)
  | More => exact more h below
  | Expression => exact begin_expression h
  | Operators => exact operators h
  | Binary => exact binary h
  | Compare => exact comparison h
  | Unary => exact unary h
  | Negate => exact negate h
  | Power => exact power h
  | Postfix => exact postfix_step h
  | Primary => exact primary h
  | Body => exact close_body h fun _ => own.closed
  | Brackets => exact close_brackets h
  | Retired => exact retired h

open declarations

private theorem keep_spare {s f span depth k}
    (h : Held u a s ks xs) (safe : Ready a ks xs f) (free : Spare a ks xs k) :
    Returns (fun r => Held u r.2 s ks xs ∧ Spare r.2 ks xs k)
      (raw.Tree.emit a f span depth) := by
  intro out call
  refine ⟨emit h safe out call,?_⟩
  unfold raw.Tree.emit raw.Tree.push_expr at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨free.known,free.idle,free.opens,free.output⟩

theorem open_target {o : opens.OpenList} (h : Held u p.tree p.stack (o.items :: ks) xs)
    (below : Rests p.tree (.Body (.Target o)) xs) :
    Leaves u ks (opens.Parser.open_target p o) := by
  unfold opens.Parser.open_target
  refine then_known (plan h rfl below) fun _ h => then_skip fun _ => ?_
  split
  · refine then_drop fun _ _ => SourceOwnedList.then_text fun _ text =>
      then_emit h (plain text) fun _ _ h => then_bundle h fun _ _ h =>
      then_known put fun _ step => ?_
    obtain ⟨h,free⟩ := h.release step
    refine then_known (keep_spare h (plain rfl) free) fun ⟨_,_⟩ ⟨next,free⟩ => ?_
    exact yield_node next free.ready
  exact Buffers.last (expr h rfl rfl trivial)

end RustM4.Configured.SourceClauseArrival.Buffers
