import Proofs.M4.SourceRunsTrees

/-! The two examples of `AccessConstruction` in complete runs. -/

open Aeneas Aeneas.Std Result

copy_runs RustM4.SourceRuns.Look.rootRowsRun RustM4.SourceRuns.Look.deniedGraph
  RustM4.SourceRuns.Look.silent

copy_text denied_text := "G(x) = { public P = x + 1\n0 }\nG.P"
copy_text missing_text := "1\nx\n0"

namespace RustM4.SourceRuns

open katlang_kernel

private theorem missing_run : KernelRuns.Look.rootRowsRun (Vect.of KernelRuns.text.name_x) (6176 * 2^113 + 1)
    (6176 * 2^113 + 0) (Vect.of KernelRuns.text.missing_text) = some () := by by_running

private theorem denied_run : seen (KernelRuns.Look.silent (Vect.of KernelRuns.text.denied_text))
    (KernelRuns.Look.deniedGraph (Vect.of KernelRuns.text.name_g) (Vect.of KernelRuns.text.name_p)
      (Vect.of KernelRuns.text.name_x) (6176 * 2^113 + 1) (6176 * 2^113 + 0)) =
      some (least 1000 1000,least 1000 1000) := by by_running

/-- The first clause of `AccessConstruction`. -/
theorem denied_access : ∃ t : RustM3.Units, ∃ out id spell wired,
    t.val = RustM2.Encoding.units "G(x) = { public P = x + 1\n0 }\nG.P" ∧
    katlang_kernel.run t = .ok out ∧ out.execution = none ∧
    out.input.root = some id ∧ Required.Charge out.input true ∧
    (∃ n, Required.DeniedAt out.input 1000 "P" n) ∧
    Rows.Decodes out.input.exposure out.input.program id spell wired ∧
    (∃ classified rounds,
      KatLang.deriveExposure (.algorithmExpr wired) = .complete classified rounds ∧
      KatLang.memberExposures classified = KatLang.memberExposures (.algorithmExpr wired) ∧
      (KatLang.neverPassingReads (.algorithmExpr wired)).map (·.map (·.member)) = some ["P"]) := by
  obtain ⟨ng,k1,s1⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨np,k2,s2⟩ := submitted KernelRuns.text.name_p.same (by decide)
  obtain ⟨nx,k3,s3⟩ := submitted KernelRuns.text.name_x.same (by decide)
  obtain ⟨t,ht,st⟩ := submitted KernelRuns.text.denied_text.same KernelRuns.text.denied_text.small
  obtain ⟨a,_,r,ds,es,ls,_,sum,h⟩ := seen_same (KernelRuns.Look.silent.same _ _ st)
    (KernelRuns.Look.deniedGraph.same _ _ s1 _ _ s2 _ _ s3 _ (digit 1 (by decide)) rfl
      _ (digit 0 (by decide)) rfl) denied_run
  obtain ⟨out,run,quiet,rfl⟩ := silent_ok r
  obtain ⟨id,spell,i,j,k,m,n,h1,h2,h3,h4⟩ := deniedGraph_ok h k1 k2 k3 (digit_integer 1 _) (digit_integer 0 _) sum
  exact ⟨t,out,id,spell,_,ht,run,quiet,h1,h2,h3,h4,denied_judged i j k m n⟩

/-- The second clause of `AccessConstruction`. -/
theorem root_rows : ∃ t : RustM3.Units, ∃ out id spell wired r,
    t.val = RustM2.Encoding.units "1\nx\n0" ∧ katlang_kernel.run t = .ok out ∧
    out.input.admission = some .Admitted ∧ out.input.root = some id ∧
    Rows.Decodes out.input.exposure out.input.program id spell wired ∧
    out.input.exposure.rows = some r ∧ Rows.written r spell = [[],["x"],[]] ∧
    exposure.rows.Exposure.gate out.input.exposure out.input.program id = .ok (.Before 1#usize) ∧
    Rows.Observation out.input.exposure spell wired (.Before 1#usize) := by
  obtain ⟨nx,k,s⟩ := submitted KernelRuns.text.name_x.same (by decide)
  obtain ⟨t,ht,st⟩ := submitted KernelRuns.text.missing_text.same KernelRuns.text.missing_text.small
  obtain ⟨_,h,_⟩ := KernelRuns.Look.rootRowsRun.same _ _ s _ (digit 1 (by decide)) rfl
    _ (digit 0 (by decide)) rfl _ _ st _ missing_run
  simp only [Look.rootRowsRun,Look.bind_iff] at h
  obtain ⟨out,run,_,h,_⟩ := h
  obtain ⟨id,i,r,h1,h2,h3,h4,h5,h6,h7⟩ := rootRows_ok h k (digit_integer 1 _) (digit_integer 0 _)
  exact ⟨t,out,id,_,_,r,ht,run,h1,h2,h3,h4,h5,h6,h7⟩

end RustM4.SourceRuns
