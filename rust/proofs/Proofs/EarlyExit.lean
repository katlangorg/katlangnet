import Proofs.Locations

/-! On a rejected supply, no outer entry or ordinary demand. On any live run, every ordinary identity is demanded at most once. -/

namespace RustM2

open KatLang katlang_kernel

namespace Application

open Aeneas.Std

/-- Event identities of ordinary VALUE demands, in occurrence order. -/
def forced (events : List evaluation.Event) : List Usize :=
  events.filterMap fun e =>
    match e with
    | .Demand i => some i
    | _ => none

theorem forced_append (left right) : forced (left ++ right) = forced left ++ forced right :=
  List.filterMap_append

theorem spread_forces (zero : Bool) (xs : ArgsList) :
    forced (visits .Spread zero xs) = [] := by
  unfold visits
  induction attempted zero xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,forced_append,ih]
    split <;> rfl

theorem ordinary_forces (zero : Bool) (xs : ArgsList) :
    forced (visits .Demand zero xs) = Elab.starts (attempted zero xs) := by
  unfold visits
  induction attempted zero xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,forced_append,ih]
    split <;> rfl

variable {t : Text} {a : syntax.Application} {r : evaluation.Report}

theorem once {w} (live : Live t w r) : (forced r.state.events.val).Nodup := by
  obtain ⟨_,s,_,_,_,trace,_⟩ := live
  change Trace t w r s at trace
  cases w with
  | Literal => rw [trace.1]; exact .nil
  | Application a =>
    simp only [Trace] at trace
    split at trace
    · rw [trace.1.1,spread_forces]; exact .nil
    split at trace
    · rw [trace.1.1,forced_append,spread_forces,List.nil_append]
      change (forced (visits .Demand (zero t a) (wants t a))).Nodup
      rw [ordinary_forces]
      exact trace.1.2.1
    rw [trace.1.1,spread_forces]
    exact .nil

theorem separate (input : Input t (callSource a)) :
    ∀ x ∈ a.arguments.val, x.expression.span.start ≠ a.site.start := by
  obtain ⟨ts,lex,rows⟩ := input.grammar
  have v := Locations.token_ranges (t := t) lex (Nat.zero_add _)
  have ids : Elab.Ids t ts := names_lexed t lex
  cases rows with
  | @call before after between n l r eq lf c o z ps bs args _ params body actual head expr kind =>
    have sub := (Elab.arguments kind ids.left.left.right).2
    intro x member
    have same := sub.subset (List.mem_map_of_mem (f := fun y => y.expression.span.start) member)
    obtain ⟨tok,mem,eq⟩ := List.mem_map.mp same
    have split := (List.pairwise_append.mp v.left.left.order).2.2
    have lt := split (⟨.Name,c⟩ : Tok) (List.mem_append_right _ (.head _)) tok mem
    change x.expression.span.start ≠ c.start
    rw [← eq]
    exact fun h => Nat.ne_of_lt lt (congrArg UScalar.val h.symm)

/-- A spread may successfully call an inner nullary body. Each such event
has that leaf's distinct position, never the outer call's position. -/
theorem outer_absent (input : Input t (callSource a)) :
    evaluation.Event.Body a.site.start ∉ opened t a := by
  intro event
  obtain ⟨x,visited,step⟩ := List.mem_flatMap.mp event
  have spread := (Execution.attempts_sublist _ _).subset visited
  have different := separate input x (List.mem_filter.mp spread).1
  split at step <;> simp [Ne.symm different] at step

/-- Before an outer entry, the caller's suspended arguments have no
completions in the returned heap. Even that error state is a public outcome. -/
theorem early_rejection (input : Input t (callSource a))
    (clean : issueFor (callSource a) = none)
    (stop : firstBad (zero t a) (spreads a) ≠ none ∨ accepts t a = false) :
    ∃ r e s, katlang_kernel.run t = .ok (.Ok r) ∧ r.answer = .ArityMismatch e ∧
      evaluation.Event.Body a.site.start ∉ r.state.events.val ∧
      forced r.state.events.val = [] ∧ completed s = [] ∧
      (KatLang.runResultM (root t (.Application a)) [[]]).runState .empty =
        (.error (arity (ident t a.name) e),s) ∧
      (countedRoot (root t (.Application a))).runState .empty =
        (.error (arity (ident t a.name) e),s) := by
  have before : ∃ atSite actual level, Rejected t a atSite actual level (opened t a) [] := by
    cases formed : firstBad (zero t a) (spreads a) with
    | none => exact ⟨_,_,_,ordinary_rejection input clean formed (stop.resolve_left (by simp [formed]))⟩
    | some bad => exact ⟨_,_,_,failed_spread input clean formed⟩
  obtain ⟨_,_,_,r,e,s,run,_,answer,_,_,_,_,trace,exit⟩ := before
  refine ⟨r,e,s,run,answer,?_,?_,trace.2.2,exit⟩
  · rw [trace.1]; exact outer_absent input
  · rw [trace.1]; exact spread_forces _ _

end Application
end RustM2
