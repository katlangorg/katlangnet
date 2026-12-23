import KatLangArityLaws.EvaluatorCore
import Proofs.FrontEnd

/-!
Production computations only. The recursion rule is KatLang's
production_folds, at completed outcomes, retaining the state in both cases.
-/

namespace RustM2.Execution

open KatLang

variable {α β : Type} {s t : EvalState} {x : α} {err : Error}

theorem bind_value {m : EvalM α} (h : m.runState s = (.ok x,t)) (k : α → EvalM β) :
    (m >>= k).runState s = (k x).runState t := by
  change (EvalM.bind m k).runState _ = _
  rw [EvalM.bind]
  simp [h]

theorem bind_failure {m : EvalM α} (h : m.runState s = (.error err,t)) (k : α → EvalM β) :
    (m >>= k).runState s = (.error err,t) := by
  change (EvalM.bind m k).runState _ = _
  rw [EvalM.bind]
  simp [h]

theorem production_ok (c : EvalCall) {a : c.Ret}
    (h : (evalStep evalUnbounded c).runState s = (.ok a,t)) :
    (evalUnbounded c).runState s = (.ok a,t) :=
  (EvaluatorCore.production_folds c s (by
    change ((evalStep evalUnbounded c).runState s).1 ≠ .incomplete
    rw [h]
    nofun)).trans h

theorem production_error (c : EvalCall)
    (h : (evalStep evalUnbounded c).runState s = (.error err,t)) :
    (evalUnbounded c).runState s = (.error err,t) :=
  (EvaluatorCore.production_folds c s (by
    change ((evalStep evalUnbounded c).runState s).1 ≠ .incomplete
    rw [h]
    nofun)).trans h

end RustM2.Execution
