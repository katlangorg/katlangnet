import Proofs.M4.RootProgress
import Proofs.M4.InactiveAnalysis

/-! A completed rewrite in a no-table submission must have passed
both entry checks. The two terminal paths already construct the
actual public return. A source with a table still needs its loading
history whenever syntax allows a request. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs} {a : Analysis}

theorem entered (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none)
    (run : acquire t d profile ops policy none = .ok l)
    (done : with_modules t cap profile ops policy none = .ok a)
    (active : a.rewrites.complete = true) :
    Absent.initialFailure l.program policy = none ∧
    preflight.source l.program l.root l.modules.enabled = .ok none := by
  cases why : Absent.initialFailure l.program policy with
  | some stop =>
    obtain ⟨_,_,_,call,_,halt⟩ := Absent.stopped_source read fit run why
    cases Result.ok_injective (call.symm.trans done)
    exact False.elim (Bool.false_ne_true (halt.applied.symm.trans active))
  | none =>
    obtain ⟨_,reason,ready⟩ := Absent.prepare read fit run
    cases reason with
    | none => exact ⟨rfl,ready.measured⟩
    | some reason =>
      obtain ⟨_,call,_,halt⟩ := Absent.structural_source read fit run why ready.measured
      cases Result.ok_injective (call.symm.trans done)
      exact False.elim (Bool.false_ne_true (halt.applied.symm.trans active))

def EntryChecks (l : Loaded) (p : budget.Policy) (inputs : Option modules.source.Inputs) :=
  inputs = none → Absent.initialFailure l.program p = none ∧
    preflight.source l.program l.root l.modules.enabled = .ok none

theorem checks (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : acquire t d profile ops policy inputs = .ok l)
    (done : with_modules t cap profile ops policy inputs = .ok a)
    (active : a.rewrites.complete = true) : EntryChecks l policy inputs := by
  rintro rfl
  exact entered read fit run done active

theorem from_table (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : acquire t d profile ops policy inputs = .ok l)
    (fetch : inputs ≠ none → d.root ≠ none → d.diagnostics.errors.val = 0 →
      SourceImage.Acquired t d profile ops inputs l) :
    SourceImage.Acquired t d profile ops inputs l := by
  by_cases idle : inputs = none ∨ d.root = none ∨ d.diagnostics.errors.val ≠ 0
  · exact SourceImage.inactive_source ParserRoom.Meter.parser_storage read fit
      (SourceImage.allocation_room read) idle run
  exact fetch (fun h => idle (.inl h)) (fun h => idle (.inr (.inl h)))
    (by by_contra no;exact idle (.inr (.inr no)))

def Fetched : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d l a,
    parser.parse t cap profile = .ok d → d.root ≠ none → d.diagnostics.errors.val = 0 →
    acquire t d profile ops policy (some table) = .ok l →
    with_modules t cap profile ops policy (some table) = .ok a →
    SourceImage.Acquired t d profile ops (some table) l

end RustM4.Configured
