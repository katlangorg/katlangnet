import Proofs.Provenance.Postfix

/-! Recovering an operand keeps its bad character, operator or nearest token as the source. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {e : Term} {a : Syntax.Arm} {p : Point}

def MaybeTerm (s : Source) (o : Option Term) := ∀ x, o = some x → TermAt s x

theorem absent (s : Source) : MaybeTerm s none := by simp [MaybeTerm]

theorem TermAt.some (h : TermAt s e) : MaybeTerm s (some e) := by
  intro x eq;cases eq;exact h

theorem PageOk.atBoundary (h : PageOk s) (i : Nat) :
    Traced s (MaybeTerm s) (Grammar.atBoundary s i) := by
  unfold Grammar.atBoundary
  dsimp only
  split
  · apply Traced.seq (problem (h.previous _) _ _)
    exact fun _ _ => .pure (h.previous i).endOf.hole.some
  split
  · exact .pure (absent _)
  apply Traced.seq (h.substitute _)
  rintro (_|t) ok
  · apply Traced.seq (claimHere s)
    intro _ _
    apply Traced.seq (problem (h.previous _) _ _)
    exact fun _ _ => .pure (h.previous i).endOf.hole.some
  exact .pure (AtEdges.hole (ok _ rfl)).some

theorem PageOk.missing (h : PageOk s) (i : Nat) :
    Traced s (MaybeTerm s) (Grammar.missing s i) := by
  unfold Grammar.missing
  split
  · apply Traced.seq (h.substitute _)
    rintro (_|t) ok
    · exact h.atBoundary i
    exact .pure (AtEdges.hole (ok _ rfl)).some
  exact h.atBoundary i

theorem standaloneAt (s : Source) (ok : Backed s t) :
    Traced s (TermAt s) (standaloneStar s t) := by
  unfold standaloneStar
  apply Traced.seq (problem ok _ _)
  intro _ _
  apply Traced.seq (starsAt s)
  intro _ _
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · exact .need trivial fun _ a => .pure a
  apply Traced.seq (claimHere s)
  exact fun _ _ => .pure (AtEdges.hole ok)

theorem PageOk.misplaced (h : PageOk s) (ok : Backed s t) (why : Problem) (plain : Plain why)
    (ordinary : Host.flags (.simple why plain) = Host.noneSet := by rfl) :
    Traced s (TermAt s) (Grammar.misplaced s t why plain) := by
  unfold Grammar.misplaced
  apply Traced.seq (problem ok _ _ ordinary)
  intro _ _
  apply Traced.seq h.skip
  exact fun _ _ => .pure (AtEdges.hole ok)

theorem PageOk.unexpected (h : PageOk s) (ok : Backed s t) :
    Traced s (TermAt s) (Grammar.unexpected s t) := by
  unfold Grammar.unexpected
  apply Traced.seq (reading s)
  intro p _
  dsimp only
  split
  · apply Traced.seq (problem ok _ _)
    intro _ _
    split
    · apply Traced.seq h.skip
      exact fun _ _ => .pure (AtEdges.hole ok)
    exact .pure (AtEdges.hole ok)
  exact .pure (AtEdges.hole ok)

theorem PageOk.literal (h : PageOk s) (mem : t ∈ s.rawTokens) :
    Traced s (TermAt s) (Grammar.literal s t) := by
  have ok := token mem
  unfold Grammar.literal
  apply Traced.seq h.consume
  intro _ _
  cases hk : t.kind <;> try exact .exclude
  all_goals
    cases hp : t.payload <;> first
      | exact .pure (ok.term (.num ⟨t,mem,_,hp,rfl⟩))
      | exact .pure (ok.term (.string ⟨t,mem,hk,hp,rfl⟩))
      | exact .pure (ok.term .boolean)
      | exact .exclude

end

/-! Each form which starts an expression supplies its own site. -/

section

variable {s : Source} {e b : Term} {a : Syntax.Arm}

set_option maxHeartbeats 1500000 in
theorem PageOk.primary (h : PageOk s) (i : Nat) :
    Traced s (TermAt s) (primaryTerm s i) := by
  have ok := h.word i
  unfold primaryTerm
  dsimp only
  cases (s.word i).kind <;> dsimp only <;> first
    | exact h.unexpected ok
    | exact h.literal (h.origin i)
    | exact h.variableTerm
    | exact standaloneAt _ ok
    | exact h.misplaced ok _ _
    | (split <;> exact h.misplaced ok _ _)
    | (apply Traced.seq (problem ok _ _);exact fun _ _ => h.negation)
    | (apply Traced.seq (h.enclosure _);rintro ⟨_,_⟩ ⟨a,b⟩;exact .pure (a.groupTerm b))
    | (apply Traced.seq h.brackets;rintro ⟨_,_⟩ ⟨a,b⟩;exact .pure (a.term (.list b)))

theorem PageOk.atom (h : PageOk s) : Traced s (TermAt s) (Grammar.atom s) := by
  unfold Grammar.atom
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · apply Traced.seq (h.missing _)
    rintro (_|e) ok
    · exact h.primary i
    exact .pure (ok _ rfl)
  exact h.primary i

end

/-! Grouping, sign and hole sites within a parameter pattern. -/

section

variable {s : Source} {t : Token} {loc id : Span} {a : Syntax.Arm} {ps : List Pat} {p : Point}

theorem holeAt (s : Source) : Traced s (PatAt s) holePattern :=
  .see fun _ log => .give log (.pure .hole)

theorem bindAt (a : AtEdges s id) {m : Syntax.NameKind} (mode : ModeAt s m) :
    Traced s (PatAt s) (bindPattern s id m) := by
  unfold bindPattern
  apply Traced.seq (bindingAt a)
  exact fun _ _ => .pure (.bind a mode)

theorem postfixMarkersAt (s : Source) (k : Kind) : Clear s (postfixMarkers s k) :=
  markersAt _ _

theorem PageOk.structural (h : PageOk s) (op : Backed s t) :
    Traced s (PatAt s) (structuralPattern s t) := by
  unfold structuralPattern
  apply Traced.seq h.consume
  intro _ _
  apply Traced.seq (reading s)
  intro p _
  dsimp only
  let closing := if t.kind = .LParen then Kind.RParen else .RBracket
  have next (run : Judgement (List Pat)) (proof : Traced s (All (PatAt s)) run) :
      Traced s (PatAt s) (do
        let ps ← run
        let endToken ← Grammar.peek s
        Grammar.expect s closing
        let loc := if endToken.kind = closing then some (across t.span endToken.span) else none
        if t.kind = .LBracket then return .list ps loc
        if let some span := loc then
          if let [entry] := ps then
            if p.errors = (← see).errors ∧ matchesCollect entry = false then
              issue .SingletonPattern span
        pure (.seq ps loc)) := by
    apply Traced.seq proof
    intro xs valid
    apply Traced.seq h.peek
    intro last good
    apply Traced.seq (h.expect _)
    intro _ _
    have span := AtEdges.join op good
    by_cases found : last.kind = closing
    · simp only [found,↓reduceIte]
      split
      · exact .pure (.list valid span.present)
      split
      · apply Traced.seq (reading s)
        intro _ _
        split
        · apply Traced.seq (problem span _ _)
          exact fun _ _ => .pure (.seq valid span.present)
        exact .pure (.seq valid span.present)
      exact .pure (.seq valid span.present)
    simp only [found,↓reduceIte]
    split
    · exact .pure (.list valid (blank _))
    exact .pure (.seq valid (blank _))
  by_cases found : (s.word p.index).kind = closing
  · rw [ite_eq_left found]
    exact next _ (.pure (nil _))
  rw [ite_eq_right found]
  exact next _ (.need trivial fun _ ok => .pure ok)

theorem numericAt (mem : t ∈ s.rawTokens) {sign : Option Span} (ok : HasEdges s sign) :
    Traced s (PatAt s) (numeric t sign) := by
  have val := token mem
  unfold numeric
  split
  · rename_i id eq
    have origin : NumberAt s id.val := ⟨t,mem,_,eq,rfl⟩
    cases sign with
    | none => exact .pure (.num val origin)
    | some loc => exact .pure (.num ((ok _ rfl).join val) origin)
  exact .exclude

theorem PageOk.minusPattern (h : PageOk s) : Traced s (PatAt s) (Grammar.minusPattern s) := by
  unfold Grammar.minusPattern
  apply Traced.seq h.consume
  intro op valid
  apply Traced.seq h.sourceToken
  intro t mem
  have atT := token mem
  split
  · apply Traced.seq (problem atT _ _)
    intro _ _
    apply Traced.seq (claimHere s)
    exact fun _ _ => holeAt _
  apply Traced.seq h.consume
  intro _ _
  repeat' first
    | exact numericAt mem (AtEdges.present valid)
    | exact holeAt _
    | apply Traced.seq (problem valid _ _)
    | (intro)
    | split

end

end RustM3.Provenance
