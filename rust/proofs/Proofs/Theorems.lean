import Proofs.Answer
import Proofs.Coordinates
import Proofs.Admitted

/-! Source-to-observation theorems. The only premise on source is the
independent judgement in Relations.Fragment. Outcomes compare the M3 projection
and the pinned KatLang production computations. -/

namespace RustM2

open Aeneas.Std katlang_kernel
open Execution

theorem execution : Front.Executes := by
  intro t w program ready
  cases w with
  | Literal l =>
    cases program with
    | Literal x =>
      change l = x at ready
      subst x
      exact literal_execution t l
    | _ => exact False.elim ready
  | Application a =>
    cases program with
    | Call head site args =>
      obtain ⟨proc,rfl,rfl⟩ := ready
      obtain ⟨r,run,_,info⟩ := Invocation.execution ⟨t,a,head,proc⟩
      exact ⟨r,run,info⟩
    | _ => exact False.elim ready

theorem source_observation : SourceObservation :=
  Front.compose execution RustM3.Fragment.preservation

theorem integrated (t : Text) (p : Parsed) (source : Input t p) :
    match issueFor p with
    | some d => ∃ r, RustM2.Projected t (.Ok r) ∧ Refusal d r
    | none => ∃ program, (∀ res, evaluation.execute program = .ok res → Projected t res) ∧
        Elab.Prepared t p.worksheet program := by
  obtain ⟨d,parse,image⟩ := RustM3.Fragment.preservation t p source
  exact Front.front t p source parse image

theorem limit_outside {t : Text} {limit} (unsupported : RustM2.Projected t (.Err limit)) :
    ¬∃ p, Input t p := by
  rintro ⟨p,h⟩
  obtain ⟨r,ok,_⟩ := source_observation t p h
  cases unsupported.unique ok

theorem malformed_source (t : Text) (p : Parsed) (source : Input t p)
    {d : elaboration.Diagnostic} (problem : issueFor p = some d) :
    ∃ r, RustM2.Projected t (.Ok r) ∧ Refusal d r := by
  obtain ⟨r,run,spec⟩ := source_observation t p source
  rw [problem] at spec
  exact ⟨r,run,spec⟩

theorem admitted_source (t : Text) (p : Parsed) (source : Input t p)
    (clean : issueFor p = none) :
    ∃ r, RustM2.Projected t (.Ok r) ∧ Live t p.worksheet r := by
  obtain ⟨r,run,result⟩ := source_observation t p source
  rw [clean] at result
  exact ⟨r,run,result⟩

theorem literal_source (t : Text) (l : syntax.Literal) (source : Input t ⟨.Literal l,none⟩) :
    ∃ r k, RustM2.Projected t (.Ok r) ∧ Live t (.Literal l) r ∧
      r.answer = .Value (.Single (literalItem l)) k ∧ k.val = 1 := by
  have ok := integrated t _ source
  change ∃ program, (∀ res, evaluation.execute program = .ok res → Projected t res) ∧
    Elab.Prepared t (.Literal l) program at ok
  obtain ⟨program,eq,ready⟩ := ok
  cases program with
  | Literal x =>
    change l = x at ready
    subst x
    obtain ⟨r,observed,live⟩ := literal_execution t l
    refine ⟨r,1#usize,eq _ observed,live,?_⟩
    simp [evaluation.execute,evaluation.State.empty,literal_value] at observed
    subst r
    simp
  | _ => exact False.elim ready

namespace Application

variable (t : Text) (a : syntax.Application)

abbrev callSource : Parsed := ⟨.Application a,none⟩
abbrev ps := patterns t a.parameters.val
abbrev zero := KatLang.needAcceptsCardinality (ps t a) 0
abbrev spreads := a.arguments.val.filter (·.spread)
abbrev opened := visits .Spread (zero t a) (spreads a)
abbrev slots := a.arguments.val.filter (contributes a.body.term)
abbrev accepts := KatLang.needAcceptsCardinality (ps t a) (slots a).length
abbrev wants := requests t a (slots a)
abbrev demands := attempted (zero t a) (wants t a)
abbrev events := opened t a ++ .Body a.site.start :: visits .Demand (zero t a) (wants t a)

variable {t a}

theorem minimum (source : Input t (callSource a)) (clean : issueFor (callSource a) = none)
    {r e} (run : RustM2.Projected t (.Ok r)) (error : r.answer = .ArityMismatch e) :
    e.minimum.val = KatLang.needMinimumSuppliedSlots (ps t a) := by
  have ok := integrated t _ source
  rw [clean] at ok
  obtain ⟨program,eq,ready⟩ := ok
  cases program with
  | Call head site args =>
    change Elab.Prepared t (.Application a) _ at ready
    obtain ⟨proc,rfl,rfl⟩ := ready
    obtain ⟨r',observed,n,_⟩ := Invocation.execution ⟨t,a,head,proc⟩
    change evaluation.execute (.Call head a.site a.arguments) = _ at observed
    have same := (eq _ observed).unique run
    cases same
    exact n _ error
  | _ => exact False.elim ready

theorem successful (source : Input t (callSource a)) (clean : issueFor (callSource a) = none)
    (formed : firstBad (zero t a) (spreads a) = none) (gate : accepts t a = true)
    (done : firstBad (zero t a) (wants t a) = none) :
    ∃ r v k s, RustM2.Projected t (.Ok r) ∧ Live t (.Application a) r ∧
      r.answer = .Value v k ∧ k.val = 1 ∧ Traced t r s (events t a) (demands t a) ∧
      (KatLang.runResultM (root t (.Application a)) [[]]).runState .empty = (.ok (value v),s) ∧
      (countedRoot (root t (.Application a))).runState .empty = (.ok (value v,k.val),s) := by
  obtain ⟨r,run,live⟩ := admitted_source t _ source clean
  have ⟨_,s,_,_,_,trace,outcome⟩ := live
  change Trace t (.Application a) r s at trace
  simp only [Trace,formed,gate,↓reduceIte,done] at trace
  obtain ⟨v,k,eq⟩ := trace.2
  rw [eq] at outcome
  exact ⟨r,v,k,s,run,live,eq,outcome.1,trace.1,outcome.2⟩

/-- Both independent public observations fail with the contexts and counts
from the actual payload. They retain the same state as the trace. -/
def Rejected (t : Text) (a : syntax.Application) (atSite : Span) (actual : Nat)
    (level : evaluation.CallLevel) (trace : List evaluation.Event) (ordinary : ArgsList) : Prop :=
  ∃ r e s, RustM2.Projected t (.Ok r) ∧ Live t (.Application a) r ∧
    r.answer = .ArityMismatch e ∧ e.minimum.val = KatLang.needMinimumSuppliedSlots (ps t a) ∧
    e.actual.val = actual ∧ e.level = level ∧ e.site = atSite ∧
    Traced t r s trace ordinary ∧
    (KatLang.runResultM (root t (.Application a)) [[]]).runState .empty =
      (.error (arity (ident t a.name) e),s) ∧
    (countedRoot (root t (.Application a))).runState .empty =
      (.error (arity (ident t a.name) e),s)

/-- A bad ordinary count never enters the outer body or demands an ordinary VALUE.
The only permitted events are the formation of the explicit spreads. -/
theorem ordinary_rejection (source : Input t (callSource a))
    (clean : issueFor (callSource a) = none)
    (formed : firstBad (zero t a) (spreads a) = none) (gate : accepts t a = false) :
    Rejected t a a.site (slots a).length .Root (opened t a) [] := by
  obtain ⟨r,run,live⟩ := admitted_source t _ source clean
  have ⟨_,s,_,_,_,trace,outcome⟩ := live
  change Trace t (.Application a) r s at trace
  simp only [Trace,formed,gate,Bool.false_eq_true,↓reduceIte] at trace
  obtain ⟨e,eq,level,whereAt,actual⟩ := trace.2
  rw [eq] at outcome
  exact ⟨r,e,s,run,live,eq,minimum source clean run eq,actual,level,whereAt,trace.1,outcome⟩

theorem failed_spread (source : Input t (callSource a)) (clean : issueFor (callSource a) = none)
    {bad : syntax.Argument} (failed : firstBad (zero t a) (spreads a) = some bad) :
    Rejected t a bad.expression.span 0 .Nested (opened t a) [] := by
  obtain ⟨r,run,live⟩ := admitted_source t _ source clean
  have ⟨_,s,_,_,_,trace,outcome⟩ := live
  change Trace t (.Application a) r s at trace
  simp only [Trace,failed] at trace
  obtain ⟨e,eq,level,whereAt,actual⟩ := trace.2
  rw [eq] at outcome
  exact ⟨r,e,s,run,live,eq,minimum source clean run eq,actual,level,whereAt,trace.1,outcome⟩

theorem failed_demand (source : Input t (callSource a)) (clean : issueFor (callSource a) = none)
    (formed : firstBad (zero t a) (spreads a) = none) (gate : accepts t a = true)
    {bad : syntax.Argument} (failed : firstBad (zero t a) (wants t a) = some bad) :
    Rejected t a bad.expression.span 0 .Nested (events t a) (demands t a) := by
  obtain ⟨r,run,live⟩ := admitted_source t _ source clean
  have ⟨_,s,_,_,_,trace,outcome⟩ := live
  change Trace t (.Application a) r s at trace
  simp only [Trace,formed,gate,↓reduceIte,failed] at trace
  obtain ⟨e,eq,level,whereAt,actual⟩ := trace.2
  rw [eq] at outcome
  exact ⟨r,e,s,run,live,eq,minimum source clean run eq,actual,level,whereAt,trace.1,outcome⟩

end Application

end RustM2
