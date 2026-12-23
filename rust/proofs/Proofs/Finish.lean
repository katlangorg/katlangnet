import Proofs.Nesting

/-! Returning from one pending delimiter consumes exactly the closer
specified by the ownership judgement. A closer left for an ancestor
remains the current token after reporting the missing closer. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer reader diagnostics recovery RustM3.Layout RustM2

variable {p : Page} {r : Reader} {ds : List Diagnostic} {cap : Nat} {os : List End}

def expectedError (t : Token) (e : End) :=
  report (.Expected (expected e) t.kind) t.span

def finishReports (r : Reader) (t : Token) (e : End) (os : List End) :=
  match close t.kind e os with
  | .Here => []
  | .Wrong | .Leave => reports r (expectedError t e)

def resumed (p : Page) (r : Reader) (t : Token) (c : Close) :=
  match c with
  | .Here => consumed r t
  | .Wrong =>
    let r' := consumed r t
    {r' with owned := some (p.word r'.at.val).span.start}
  | .Leave => r

theorem finish (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (w : Usize) (e : End) (m : Matches r.owed (e::os)) :
    let t := p.word r.at.val
    ∃ o n, Reader.finish r e w =
      .ok (resumed p {over r w with owed := o,notes := n} t (close t.kind e os)) ∧
      Matches o os ∧ Retains n (ds ++ finishReports r t e os) cap := by
  obtain ⟨o,get,ok⟩ := pop m
  let q := {over r w with owed := o}
  let t := p.word r.at.val
  have look : Reader.current q = .ok t := current (r := q) h
  have want : End.kind e = .ok (expected e) := by cases e <;> rfl
  have dec := expect ok e t
  have pull := move q t look
  obtain ⟨n,here',good⟩ := here (r := q) h kept room (.Expected (expected e) t.kind)
  have skip := skipped (r := {q with notes := n}) h
  simp only [Reader.finish,(exit r w).1,bind_ok,show (over r w).owed = r.owed from rfl,get,
    ← show q = {over r w with owed := o} from rfl,look,dec]
  change ∃ a b, _ = Result.ok (resumed p _ t (close t.kind e os)) ∧ Matches a os ∧
    Retains b (ds ++ finishReports r t e os) cap
  cases c : close t.kind e os with
  | Here =>
    refine ⟨o,r.notes,?_,ok,?_⟩
    · simp [pull,resumed]; rfl
    simpa [finishReports,c] using kept
  | Wrong =>
    refine ⟨o,n,?_,ok,?_⟩
    · simp only [want,bind_ok,here',skip]
      rfl
    simp only [finishReports,c]
    exact good
  | Leave =>
    refine ⟨o,n,?_,ok,?_⟩
    · simp only [want,bind_ok,here']
      rfl
    simp only [finishReports,c]
    exact good

theorem enclosing (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (w : Usize) (e : End) (m : Matches r.owed (e::os))
    (other : (p.word r.at.val).kind ≠ expected e)
    (owed : (p.word r.at.val).kind ∈ os.map expected) :
    ∃ r', Reader.finish r e w = .ok r' ∧ r'.at = r.at ∧ r'.tape = r.tape ∧
      Matches r'.owed os ∧ r'.nesting.val = r.nesting.val - w.val ∧
      Retains r'.notes (ds ++ reports r (expectedError (p.word r.at.val) e)) cap := by
  obtain ⟨o,n,run,ok,hist⟩ := finish h kept room w e m
  simp [finishReports,resumed,close,other,owed] at run hist
  exact ⟨_,run,rfl,rfl,ok,(exit r w).2,hist⟩

end RustM3.Recovery
