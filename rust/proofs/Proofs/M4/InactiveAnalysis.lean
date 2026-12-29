import Proofs.M4.Unfetched
import Proofs.M4.StandaloneImage
import Proofs.M4.Tokenless

/-! The acquisition part of lookup for a returned configured analysis.
The root parser's error count is independent of the diagnostic cap.
The empty-token case also removes both storage premises. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering

variable {t : RustM3.Units} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {ops : Slice prelude.Operation} {policy : budget.Policy}
    {inputs : Option modules.source.Inputs} {l : Loaded}

theorem inactive_source (storage : Completion.ParserStorage)
    (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (small : 4 * (allocationCount d + 360) ≤ 3 * Usize.max)
    (skip : inputs = none ∨ d.root = none ∨ d.diagnostics.errors.val ≠ 0)
    (run : acquire t d profile ops policy inputs = .ok l) :
    Acquired t d profile ops inputs l := by
  cases inputs with
  | none => exact standalone storage read (sufficient small fit) run
  | some table =>
    obtain ⟨_,_,parse,first,budget,_⟩ := storage t cap profile
    cases Result.ok_injective (parse.symm.trans read)
    obtain ⟨_,p,v,stage,extra⟩ :=
      initial_more (left := Resources.count table.resources.val)
        (ops := ops) first budget (Resources.sufficient small fit)
    have quiet : SkipsFetch v p d := by
      rcases skip with bad | empty | errors
      · cases bad
      · exact .inr (by simp [empty])
      · exact .inl (fun eq => errors (by rw [eq];rfl))
    exact (stage.skipped (extra.room.space.restrict (Nat.le_succ _)).words quiet run).1

theorem inactive_analysis {a : Analysis}
    (fit : CallerTables.Fits ops inputs) (normal : ¬Loading.Over t inputs)
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (skip : a.document.tokens.val = [] ∨
      (Completion.ParserStorage ∧ 4 * (allocationCount a.document + 360) ≤ 3 * Usize.max ∧
        (inputs = none ∨ a.document.root = none ∨ a.document.diagnostics.errors.val ≠ 0))) :
    ∃ l, parser.parse t cap profile = .ok a.document ∧
      acquire t a.document profile ops policy inputs = .ok l ∧
      Acquired t a.document profile ops inputs l ∧ katlang_kernel.complete l = .ok a := by
  have parse := (Route.entry run normal).1
  rw [Route.normal normal,parse,bind_ok] at run
  obtain ⟨l,load,done⟩ := returned run
  refine ⟨l,parse,load,?_,done⟩
  rcases skip with empty | ⟨store,small,why⟩
  · obtain ⟨_,_,call,seen,_⟩ := tokenless parse empty fit policy
    cases Result.ok_injective (call.symm.trans load)
    exact seen
  exact inactive_source store parse fit small why load

end RustM4.SourceImage
