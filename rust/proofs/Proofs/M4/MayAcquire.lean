import Proofs.M4.SingleTier

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {c : Changes} {w : KatLang.Ident} {mode : scope.Chain}
variable {r : Row} {a : Summary}

def waitFor (c : Changes) (i : graph.Instance) := do
  let d ← Changes.wait c i
  Result.ok (true,d)

def later (r : Row) (f : Facts) (s : scope.Scopes) (n : graph.Name) (mode : scope.Chain)
    (c : Changes) := queries.may_gain_parameter_loop r.data.parent f s n mode c

def check (r : Row) (f : Facts) (s : scope.Scopes) (n : graph.Name) (mode : scope.Chain)
    (c : Changes) := do
  let summaryAt ← Facts.summary f r.id
  if summaryAt.complete then later r f s n mode c
  else
    let blocked ← scope.Scopes.impl.excluded s r.id n
    if blocked then later r f s n mode c
    else
      let possible ← scope.Index.get f.candidates r.id n
      if core.option.Option.is_some possible then waitFor c r.id else later r f s n mode c

theorem gain_step (f : Facts) (c : Changes) (row : Represents s n w mode r) :
    queries.may_gain_parameter_loop (some r.id) f s n mode c =
      if admits mode r.data then check r f s n mode c else later r f s n mode c := by
  rw [queries.may_gain_parameter_loop.eq_def]
  have found := retrieve row
  cases mode with
  | Lexical => simp [found,admits,check,later,waitFor]; rfl
  | OpenHead =>
    cases h : r.data.ingress with
    | none => simp [found,admits,h,check,later,waitFor]; rfl
    | some how => cases how <;> simp [found,admits,h,check,later,waitFor] <;> rfl

theorem candidate (c : Changes) (row : Represents s n w mode r)
    (atLevel : f.summaries.val[r.id.val]? = some a)
    (excluded : Aligned s.excluded) (entries : Aligned f.candidates) :
    (Candidate f s n mode r ∧
        queries.may_gain_parameter_loop (some r.id) f s n mode c = waitFor c r.id) ∨
    (¬ Candidate f s n mode r ∧
        queries.may_gain_parameter_loop (some r.id) f s n mode c = later r f s n mode c) := by
  rw [gain_step f c row]
  obtain ⟨neg,lookup,no⟩ := indexed excluded r.id n
  obtain ⟨pos,possible,yes⟩ := indexed entries r.id n
  have blocked : scope.Scopes.impl.excluded s r.id n = .ok neg.isSome := by
    simp [scope.Scopes.impl.excluded,lookup]
  cases h : admits mode r.data
  · right
    simp [Candidate,h]
  cases complete : a.complete <;> cases neg <;> cases pos <;>
    simp [Candidate,h,atLevel,complete,←no (),←yes (),check,summary atLevel,blocked,possible]

end RustM4.Lookup
