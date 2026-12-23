import Proofs.Provenance.Operands

/-! Collecting bindings, misplaced markers and contextual meta. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {id : Span} {e : Term} {a : Syntax.Arm}

theorem PageOk.collect (h : PageOk s) :
    Traced s (PatAt s) (collectPattern s) := by
  unfold collectPattern
  apply Traced.seq h.consume
  intro first origin
  apply Traced.seq (starsAt _)
  intro n _
  apply Traced.seq h.peek
  intro t valid
  split
  · split
    · apply Traced.seq h.consume
      intro _ _
      apply Traced.seq (problem (AtEdges.join origin valid) _ _)
      exact fun _ _ => bindAt valid (m := .fixed) trivial
    apply Traced.seq h.prior
    intro last ok
    apply Traced.seq (problem (AtEdges.join origin ok) _ _)
    exact fun _ _ => holeAt _
  split
  · apply Traced.seq (problem origin _ _)
    intro _ _
    split
    · exact .need trivial fun _ a => .pure a
    exact holeAt _
  apply Traced.seq h.consume
  intro _ _
  split
  · apply Traced.seq (problem (AtEdges.join origin valid) _ _)
    exact fun _ _ => bindAt valid (m := .fixed) trivial
  apply Traced.seq (postfixMarkersAt s _)
  intro _ _
  split
  · apply Traced.seq (problem valid _ _)
    exact fun _ _ => bindAt valid (m := .collect first.span) origin
  exact bindAt valid (m := .collect first.span) origin

theorem PageOk.misplacedGrace (h : PageOk s) :
    Traced s (PatAt s) (Grammar.misplacedGrace s) := by
  unfold Grammar.misplacedGrace
  apply Traced.seq h.consume
  intro t origin
  apply Traced.seq (tildesAt s)
  intro _ _
  apply Traced.seq h.peek
  intro id ok
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · apply Traced.seq h.consume
    intro _ _
    apply Traced.seq (postfixMarkersAt s _)
    intro _ _
    apply Traced.seq h.prior
    intro last atLast
    apply Traced.seq (problem (AtEdges.join origin atLast) _ _)
    exact fun _ _ => bindAt ok (m := .fixed) trivial
  apply Traced.seq h.prior
  intro last atLast
  apply Traced.seq (problem (AtEdges.join origin atLast) _ _)
  intro _ _
  split
  · exact holeAt _
  exact .need trivial fun _ a => .pure a

theorem PageOk.patName (h : PageOk s) :
    Traced s (PatAt s) (identifierPattern s) := by
  unfold identifierPattern
  apply Traced.seq h.consume
  intro t atT
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · apply Traced.need
    · trivial
    intro x ok
    change PatAt s x at ok
    rw [Grammar.join]
    split
    · cases ok with | bind a _ => exact .pure (.bind a trivial)
    apply Traced.seq h.prior
    intro last e
    apply Traced.seq (problem (AtEdges.join atT e) _ _)
    exact fun _ _ => .pure ok
  repeat' first
    | exact bindAt atT (m := .fixed) trivial
    | apply Traced.seq (postfixMarkersAt s _)
    | apply Traced.seq (seeIndex s)
    | (apply Traced.seq h.prior;intro last e
       apply Traced.seq (problem (AtEdges.join atT e) _ _))
    | (intro)
    | dsimp only
    | split

end

/-! Skipped braces, nested patterns and binder lists retain source coordinates. -/

section

variable {s : Source} {t u : Token} {a : Syntax.Arm} {p : Point}

theorem keepNotes (ts : List Token) (p : Point) :
    (ts.foldl Point.advance p).notes = p.notes := by
  induction ts generalizing p with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih];rfl

theorem keepUsed (ts : List Token) (p : Point) :
    (ts.foldl Point.advance p).used = p.used := by
  induction ts generalizing p with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih];rfl

theorem takeWordsAt (s : Source) (n : Nat) : Clear s (takeWords s n) := by
  apply reviseLog
  intro p h
  unfold LogAt
  rw [keepNotes,keepUsed]
  exact h

theorem PageOk.invalidPattern (h : PageOk s) (seen : Backed s t) :
    Traced s (PatAt s) (Grammar.invalidPattern s t) := by
  unfold Grammar.invalidPattern
  repeat' first
    | exact holeAt _
    | apply Traced.seq (h.substitute _)
    | apply Traced.seq (problem seen _ _)
    | apply Traced.seq (seeIndex s)
    | apply Traced.seq (takeWordsAt s _)
    | apply Traced.seq (claimHere s)
    | apply Traced.seq h.skip
    | (intro)
    | dsimp only
    | split

set_option maxHeartbeats 1300000 in
theorem PageOk.bodyPat (h : PageOk s) (mem : t ∈ s.rawTokens) :
    Traced s (PatAt s) (Grammar.bodyPat s t) := by
  have ok := token mem
  unfold Grammar.bodyPat
  cases hk : t.kind <;> dsimp only <;> first
    | exact h.invalidPattern ok
    | exact h.collect
    | exact h.misplacedGrace
    | exact h.minusPattern
    | exact h.patName
    | exact h.structural ok
    | (apply Traced.seq h.consumeToken
       intro u val
       first
         | exact numericAt val (blank _)
         | exact .pure (.boolean ok)
         | cases payload : t.payload <;> first
           | exact .pure (.string ok ⟨_,t,mem,hk,payload,rfl⟩)
           | exact .exclude)

theorem PageOk.pattern (h : PageOk s) :
    Traced s (PatAt s) (patternTerm s) := by
  apply h.weighted
  apply Traced.seq h.sourceToken
  exact fun _ good => h.bodyPat good

theorem PageOk.patterns (h : PageOk s) :
    Traced s (All (PatAt s)) (Grammar.patterns s) := by
  unfold Grammar.patterns
  apply Traced.need
  · trivial
  intro x a
  apply Traced.seq (seeIndex s)
  intro i _
  dsimp only
  split
  · apply Traced.seq h.consume
    exact fun _ _ => .need trivial fun _ ok => .pure (All.cons a ok)
  split
  · exact .pure (single a)
  apply Traced.seq (h.separate (h.word _) _ _)
  exact fun _ _ => .need trivial fun _ ok => .pure (All.cons a ok)

end

/-! Head checks preserve the binder and marker endpoints within every level. -/

section

variable {s : Source} {id : Span} {b : Term} {a : Syntax.Arm} {ps : List Pat} {p : Point}

mutual
  theorem fixedAt (p : Pat) (ok : PatAt s p) (del prev : Bool) :
      PatAt s (repairedItem del prev p) := by
    cases p with
    | bind id k =>
      cases ok with
      | bind nameAt mode =>
        cases k <;> simp only [repairedItem]
        · exact .bind nameAt trivial
        · split <;> first | exact .bind nameAt trivial | exact .bind nameAt mode
        split <;> exact .bind nameAt trivial
    | seq xs o =>
      cases ok with
      | seq a b => rw [repairedItem];exact .seq (repairAt xs a _ _) b
    | list xs o =>
      cases ok with
      | list a b => rw [repairedItem];exact .list (repairAt xs a _ _) b
    | _ => simp only [repairedItem];exact ok
  theorem repairAt (xs : List Pat) (ok : All (PatAt s) xs) (del prev : Bool) :
      All (PatAt s) (repair del prev xs) := by
    cases xs with
    | nil => rw [repair];exact nil _
    | cons x xs =>
      rw [repair]
      exact All.cons (fixedAt x ok.head _ _) (repairAt xs ok.tail _ _)
end

mutual
  theorem nestedAt (p : Pat) (ok : PatAt s p) :
      All (PatAt s) (descendants p) := by
    cases p with
    | seq xs o => cases ok with | seq a _ => rw [descendants];exact flattenedAt xs a
    | list xs o => cases ok with | list a _ => rw [descendants];exact flattenedAt xs a
    | _ => simp only [descendants];exact nil _
  theorem flattenedAt (xs : List Pat) (ok : All (PatAt s) xs) :
      All (PatAt s) (flattened xs) := by
    cases xs with
    | nil => rw [flattened];exact nil _
    | cons x xs =>
      rw [flattened]
      exact All.cons ok.head ((nestedAt x ok.head).append (flattenedAt xs ok.tail))
end

theorem namesAt (h : All (PatAt s) ps) : All (AtEdges s) (ps.filterMap patternName) := by
  intro id mem
  obtain ⟨p,hp,get⟩ := List.mem_filterMap.mp mem
  have good := h p hp
  cases good <;> simp [patternName] at get
  subst id;assumption

theorem oneMode (del seen : Bool) (x : Pat) :
    matchesCollect (repairedItem del seen x) = (!seen && matchesCollect x) := by
  cases x with
  | bind id k => cases k <;> cases seen <;> cases del <;> rfl
  | _ => cases seen <;> rfl

theorem singleCollector (del seen : Bool) (ps : List Pat) :
    (repair del seen ps).countP matchesCollect ≤ (if seen then 0 else 1) := by
  induction ps generalizing seen with
  | nil => simp [repair]
  | cons p ps ih =>
    rw [repair,List.countP_cons,oneMode]
    cases seen <;> cases flag : matchesCollect p <;> simp <;>
      first | exact ih _ | simpa using ih true

theorem headAt (nameAt : AtEdges s id) (psOk : All (PatAt s) ps) :
    Traced s (fun xs => All (PatAt s) xs ∧ xs.countP matchesCollect ≤ 1) (checkedHead s id ps) := by
  unfold checkedHead
  repeat' first
    | exact Traced.pure ⟨repairAt ps psOk _ _,singleCollector _ false ps⟩
    | apply Traced.seq (problem nameAt _ _)
    | (intro)
    | dsimp only
    | split

end

end RustM3.Provenance
