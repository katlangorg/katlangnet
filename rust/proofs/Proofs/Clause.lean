import Proofs.Marks

/-! Completeness of the clause-head probe, including every negative probe.
The measured interval ends at the closing parenthesis even when a
following declaration marker is detached and will need a diagnostic. -/

namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer

variable {p : Page} {t : layout.Tape} {i : Usize}

private theorem absent {i} (bad : ∀ j, ¬Clause p i j) : MaybeClose p i none :=
  ⟨by simp,fun j h => (bad j h).elim⟩

theorem clauseProbe (h : Aligned p t) (lt : i.val < t.end.val)
    (bounds : Boundaries h (i.val+1)) (runs : Streaks h (i.val+1)) :
    ∃ r, layout.Tape.clause_close t i = .ok r ∧ MaybeClose p i.val r := by
  have one := h.next i lt
  by_cases left : (p.word (i.val+1)).kind = .LParen
  case neg =>
    exact ⟨none,by simp [layout.Tape.clause_close,index_next,h.token,sameKind,one,left],
      absent (fun _ shape => left shape.1)⟩
  by_cases line : (p.word (i.val+1)).line = (p.word i.val).line
  case neg =>
    have diff := mt RustM2.eqval.mpr line
    exact ⟨none,by simp [layout.Tape.clause_close,index_next,h.token,sameKind,one,left,diff,bne_iff_ne],
      absent (fun _ shape => line shape.2.1)⟩
  have room : i.val+1 < t.end.val := by
    have ne : (p.word (i.val+1)).kind ≠ .EndOfFile := by simp [left]
    rw [ne_eq,p.final,←h.last] at ne
    omega
  have two := h.next (inc i) (by omega)
  rw [one] at two
  let r := (h.cell (i.val+2)).barrier
  have stop := bounds (i.val+2) (by omega) room
  have uniqueClose (j : Nat) (w : Clause p i.val j) : r.val = j :=
    stop.atClose j w.2.2.1 (.inl w.2.2.2.1)
  simp only [layout.Tape.clause_close,index_next,bind_ok,h.token,sameKind,h.entry,one,two,
    left,line,decide_true,ite_true]
  by_cases right : (p.word r.val).kind = .RParen
  case neg =>
    refine ⟨none,?_,absent (fun j w => ?_)⟩
    · simp [r] at right
      simp [right]
    rw [uniqueClose j w] at right
    exact right w.2.2.2.1
  have within : r.val < t.end.val := by
    have ne : (p.word r.val).kind ≠ .EndOfFile := by simp [right]
    rw [ne_eq,p.final,←h.last] at ne
    omega
  have order : i.val+2 ≤ r.val := stop.balanced.order
  obtain ⟨e,get,after⟩ := markers h r within (fun j lo => runs j (by omega))
  have actual : Clause p i.val r.val ↔ Equals p r.val e.val := by
    constructor
    · intro shape
      obtain ⟨k,marks,eq⟩ := shape.2.2.2.2
      exact marks.unique after ▸ eq
    exact fun eq => ⟨left,line,stop.balanced,right,e.val,after,eq⟩
  by_cases eq : Equals p r.val e.val
  · have kind := eq.1
    have same := eq.2
    refine ⟨some r,?_,fun u eq => by cases eq;exact actual.mpr ‹Equals p r.val e.val›,?_⟩
    · unfold r at *
      simp [right,get,kind,same]
    exact fun j w => congrArg some (uniqueClose j w)
  refine ⟨none,?_,absent (fun j w => ?_)⟩
  · unfold Equals at eq
    unfold r at *
    simp [right,get]
    exact fun k l => (eq ⟨k,RustM2.eqval.mpr l⟩).elim
  rw [←uniqueClose j w] at w
  exact eq (actual.mp w)

end RustM3.Layout
