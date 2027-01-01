import Proofs.M4.SourceSheetResolutionBoundary
import Proofs.M4.SourceRunsChecks

/-! A concrete, admitted worksheet refutes the quantified resolution
contract. Use the existing kernel reduction and the simulation theorem
for the extracted analyzer, including its fixed capacity and profile. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open RustM4.SourceRuns

private def sample : Text := Slice.from [70#u16,40#u16,120#u16,41#u16,61#u16,120#u16,10#u16,
    70#u16,40#u16,116#u16,114#u16,117#u16,101#u16,41#u16] (by simp; scalar_tac)

private noncomputable def verdict : KernelRuns.Analysis → Option Unit :=
  KernelRuns.Analysis.rec (motive := fun _ => Option Unit)
    (fun _ _ v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => KernelRuns.Look.admitted v)

private theorem executes :
    (KernelRuns.analyze (Vect.of [70,40,120,41,61,120,10,70,40,116,114,117,101,41]) 1000 .Native).bind
      verdict = some () := by by_running

private theorem accepted : ∃ a, analyze sample lexer.MAX_NOTICES .Native = .ok a ∧
    a.admission = some .Admitted := by
  obtain ⟨copy,run,ok⟩ := Option.bind_eq_some_iff.mp executes
  have same := Lists.of (nums_items sample.val)
  obtain ⟨a,analysis,paired⟩ := KernelRuns.analyze.same _ sample same _ lexer.MAX_NOTICES
    (by rw [lexer.MAX_NOTICES]; rfl) _ .Native .Native _ run
  have relation : ∀ {y x}, KernelRuns.Analysis.same y x → verdict y = some () →
      x.admission = some .Admitted := by
    intro y x proof seen
    induction proof using KernelRuns.Analysis.same.rec
    obtain ⟨_,admitRun,_⟩ := KernelRuns.Look.admitted.same _ _ (by assumption) () seen
    exact Look.admitted_ok admitRun
  exact ⟨a,analysis,relation paired ok⟩

private abbrev glyph (i : Nat) (a : i ≤ UScalar.cMax .Usize := by decide)
    (b : i+1 ≤ UScalar.cMax .Usize := by decide) : Span :=
  ⟨UScalar.ofNat i a,UScalar.ofNat (i+1) b⟩

/-- The historical grammar admits `F(x)=x` followed by `F(true)`. -/
private theorem witness :
    ∃ (p : Parsed) (w : syntax.Application), Input sample p ∧ issueFor p = none ∧
      p.worksheet = .Application w ∧ w.parameters.val ≠ [] := by
  let ps : alloc.vec.Vec syntax.Parameter := alloc.vec.Vec.from [⟨glyph 2,false⟩] (by simp; scalar_tac)
  let arg : syntax.Expression := ⟨.Literal (.Boolean true),extent (glyph 9) (glyph 12)⟩
  let args := alloc.vec.Vec.from [syntax.Argument.mk arg false] (by simp; scalar_tac)
  let body : syntax.Expression := ⟨.Reference (glyph 5),glyph 5⟩
  let w : syntax.Application := ⟨glyph 0,ps,body,glyph 7,extent (glyph 7) (glyph 13),args⟩
  refine ⟨⟨.Application w,none⟩,w,⟨by decide,?_,?_⟩,rfl,rfl,by simp [w,ps]⟩
  · refine ⟨_,?_,Rows.call (before := []) (after := []) (between := [])
      (l := glyph 1) (r := glyph 3) (eq := glyph 4) (lf := glyph 6) (o := glyph 8)
      (n := glyph 0) (c := glyph 7) (z := glyph 13)
      ps body args (.some (.one (.fixed (s := glyph 2)))) (.parameter (s := glyph 5))
      (.some (.one (.one (.boolean (s := extent (glyph 9) (glyph 12)) (b := true)))))⟩
    repeat first
      | exact Spells.nil _
      | refine Spells.symbol (by constructor) rfl rfl ?_
      | refine Spells.word (rest := []) (by unfold letter; decide) (by simp)
          (by simp; unfold constituent letter; decide) (.id (by decide)) rfl rfl ?_
      | refine Spells.word (rest := [114#u16,117#u16,101#u16]) (by unfold letter; decide)
          (by simp; unfold constituent letter; decide)
          (by simp; unfold constituent letter; decide) (.yes (by decide)) rfl rfl ?_
  · change Closed sample w none
    refine ⟨by decide,rfl,?_,by decide,?_,.inr rfl⟩
    · simp [w,args,arg]
    intro u eq
    cases syntax.Term.Reference.inj eq
    decide

/-- A single input with actual admission and an actual return of
`resolve`. The auxiliary dictionary alone rules out presentation. -/
theorem counterexample :
    ∃ t p g l x row c m s r a, Entered t p g l x row c ∧ Started l m s ∧
      resolve s l.root = .ok r ∧ analyze t lexer.MAX_NOTICES .Native = .ok a ∧
      a.admission = some .Admitted ∧ ¬ Solved t g l r p.worksheet := by
  obtain ⟨p,w,input,clean,call,ps⟩ := witness
  obtain ⟨a,analysis,admitted⟩ := accepted
  obtain ⟨d,b,g,v,q,l,z,h⟩ := stages input analysis
  obtain ⟨x,row,c,load⟩ := h.loaded input clean
  have entry : Entered sample p g l x row c := ⟨input,clean,d,h.read,h.load,load⟩
  obtain ⟨m,s,start⟩ := h.opened load (SourceSheetBudget.source_sheet_budget entry)
  have path := h.run
  rw [passes,start.run,bind_ok] at path
  simp only [uncurry_apply_pair] at path
  obtain ⟨r,run,_⟩ := returned path
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,forget entry,start,run,analysis,admitted,fun post => ?_⟩
  obtain ⟨_,drawn⟩ := post.drawn
  rw [call] at drawn
  exact no_presentation ps drawn

theorem not_resolving : ¬ Resolving := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,entry,start,run,_,_,bad⟩ := counterexample
  exact fun solve => bad (solve entry start _ run)

end RustM4.Sheet.SourceSheetResolution
