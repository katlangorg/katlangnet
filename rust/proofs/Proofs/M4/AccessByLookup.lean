import Proofs.M4.LookupForest
import Proofs.M4.AggregateProgress

/-! The two concrete witnesses still require decoding against the
canonical model. For the universal clause, lookup supplies parsing,
acquisition, lexical origins and the actual scope table. Holder
addresses are needed only on eligible source with a root. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel RustM3.Projection SourceImage

def Witnesses : Prop :=
  (∃ t : RustM3.Units, ∃ out id spell wired,
    t.val = RustM2.Encoding.units "G(x) = { public P = x + 1\n0 }\nG.P" ∧
    katlang_kernel.run t = .ok out ∧ out.execution = none ∧
    out.input.root = some id ∧ Required.Charge out.input true ∧
    (∃ n, Required.DeniedAt out.input 1000 "P" n) ∧
    Rows.Decodes out.input.exposure out.input.program id spell wired ∧
    (∃ classified rounds,
      KatLang.deriveExposure (.algorithmExpr wired) = .complete classified rounds ∧
      KatLang.memberExposures classified = KatLang.memberExposures (.algorithmExpr wired) ∧
      (KatLang.neverPassingReads (.algorithmExpr wired)).map (·.map (·.member)) = some ["P"])) ∧
  (∃ t : RustM3.Units, ∃ out id spell wired r,
    t.val = RustM2.Encoding.units "1\nx\n0" ∧ katlang_kernel.run t = .ok out ∧
    out.input.admission = some .Admitted ∧ out.input.root = some id ∧
    Rows.Decodes out.input.exposure out.input.program id spell wired ∧
    out.input.exposure.rows = some r ∧ Rows.written r spell = [[],["x"],[]] ∧
    exposure.rows.Exposure.gate out.input.exposure out.input.program id = .ok (.Before 1#usize) ∧
    Rows.Observation out.input.exposure spell wired (.Before 1#usize))

theorem no_holders {l : Loaded}
    (none : ∀ i, ¬Holder l.program i) : Deconstructions l :=
  ⟨fun i _ h => False.elim (none i h.1),fun _ _ => none _,
    fun _ _ _ _ => none _,fun _ _ _ _ => none _⟩

theorem access_by_lookup (lookup : Completion.SourceLookup) (examples : Witnesses)
    (holders : ∀ text cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a id l, with_modules text cap profile ops policy inputs = .ok a →
      a.root = some id → Eligible a →
      katlang_kernel.acquire text a.document profile ops policy inputs = .ok l →
      Acquired text a.document profile ops inputs l →
      (∃ i, Holder l.program i) → Deconstructions l) :
    Completion.AccessConstruction := by
  refine ⟨examples.1,examples.2,?_⟩
  intro t cap profile ops policy inputs fit
  by_cases over : Loading.Over t inputs
  · obtain ⟨a,call,_⟩ := Configured.refused over cap profile ops policy
    refine ⟨a,call,?_⟩
    intro id root
    cases (Route.refused_root call over).hidden.symm.trans root
  obtain ⟨_,l,a,read,run,call,image,reached⟩ := lookup.2.2 t cap profile ops policy inputs fit over
  cases Result.ok_injective (read.symm.trans (Route.entry call over).1)
  refine ⟨a,call,?_⟩
  intro id root ok
  obtain ⟨_,s,built,_,owners,_⟩ := reached ok.2.2.2.2.2.1
  have facts : Deconstructions l := by
    by_cases has : ∃ i, Holder l.program i
    · exact holders _ _ _ _ _ _ fit a id l call root ok run image has
    exact no_holders fun i h => has ⟨i,h⟩
  obtain ⟨layout,rows⟩ := records call root ok
  exact ⟨layout,physical_from_origins call root ok run image built owners facts,rows⟩

end RustM4.Access.Placement
