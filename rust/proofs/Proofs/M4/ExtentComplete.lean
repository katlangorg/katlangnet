import Proofs.M4.ExtentExpressions
import Proofs.M4.ExtentDispatch

/-! The loader can enumerate the parsed document, including a tree
returned with pending actions after recovery stopped. With no module
table the actual acquisition then produces the recorded sequence of
unavailable directives for every fitting set of caller operations. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

theorem dispatch {text}
    (prior : Active p) (live : p.input.stopped = false)
    (pop : parser.Stack.pop p.stack = .ok (some x,s))
    (step : Machine.dispatch text {p with stack := s} x = .ok q) : Active q := by
  by_cases closed : x = .Exit
  · subst x
    cases Result.ok_injective step
    obtain ⟨xs,flag,stack,saved,typed⟩ := prior
    cases xs with
    | nil => rw [Machine.done stack] at pop; cases Result.ok_injective pop
    | cons y ys =>
      obtain ⟨after,get,next⟩ := Machine.pop stack
      have pair := Result.ok_injective (get.symm.trans pop)
      have act : y = .Exit := Option.some.inj (congrArg Prod.fst pair)
      have stackEq : after = s := congrArg Prod.snd pair
      subst y after
      exact ⟨ys,flag,next,saved.pop rfl,fun _ => typed live⟩
  have h := Start.pop prior live pop closed
  cases x with
  | Body => exact bodies h step
  | Expr => exact Expr.expressions h step
  | Pattern =>
    exact Tail.active (Pass.patterns {p with stack := s} text _ q step (h.tail rfl))
  | Exit => contradiction

theorem reached {w : Driver.SourceFile} (path : Reached w p) : Active p := by
  induction path with
  | start => exact initial _
  | next _ live pop step ih => exact dispatch ih live pop step

theorem indices {t cap profile d} (read : parser.parse t cap profile = .ok d) :
    Indices d.tree := by
  refine Configured.Absent.returned_indices ?_ read
  intro w q seen
  obtain ⟨_,_,_,⟨_,_,ok,cap⟩,_⟩ := reached seen
  exact ok.indices (by omega) (Meter.reached Meter.actions seen)

theorem no_table {t cap profile d} {ops : Slice prelude.Operation}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (policy : budget.Policy) : Configured.Absent.Acquires t d ops profile policy :=
  Configured.Absent.closed read fit (indices read) policy

theorem parse_acquire (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    {ops : Slice prelude.Operation} (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d, parser.parse t cap profile = .ok d ∧ Configured.Absent.Acquires t d ops profile policy := by
  obtain ⟨d,_,read,_⟩ := Meter.parser_storage t cap profile
  exact ⟨d,read,no_table read fit policy⟩

end RustM4.ParserRoom.Extent
