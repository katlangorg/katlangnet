import KatLangArityLaws.AliasPreparation
import KatLangArityLaws.RepeatedNameLaws

open KatLang KatLang.AdmittedSet

/-!
# One alias kind per prepared declaration (E-20)

Work directly with the reference list of `declarationDifferencesIn.go`. A level can
arrive before the first algorithm. Its lists constrain admission, but the algorithm slot
is filled only on adoption. A later level cannot reset that slot.
-/

namespace KatLang.AliasPreparation

private theorem no_differences {e} (h : declarationViolation? e = none) :
    declarationDifferences e = [] := by
  have hc : declarationConflict? e = none := Option.map_eq_none_iff.mp h
  unfold declarationConflict? at hc
  apply Classical.byContradiction
  intro hn
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hn
  have hr : x.rank ∈ [0, 1, 2, 3, 4] := by cases x <;> simp [DeclarationField.rank]
  exact List.find?_eq_none.mp (List.findSome?_eq_none_iff.mp hc _ hr) _ hx (by simp)

private theorem comparison {x y : DeclarationOccurrence} {a b : Algorithm}
    (ha : x.algorithm = some a) (hb : y.algorithm = some b)
    (ra : a.isBuiltin = false) (rb : b.isBuiltin = false)
    (h : declarationDifference? x y = none) : kind a = kind b := by
  unfold declarationDifference? at h
  rw [ha, hb] at h
  cases a <;> cases b <;> try rfl
  all_goals simp [Algorithm.isBuiltin, declarationBodyDifference?, kind] at ra rb h ⊢
  all_goals split at h <;> simp_all <;> split at h <;> simp_all

private abbrev Refs := List (PropertyIdentity × DeclarationOccurrence)

private def current (rs : Refs) (d : PropertyIdentity) : Option Algorithm :=
  (rs.find? fun r => r.1 == d).bind fun r => r.2.algorithm

private def adopt (rs : Refs) (d : PropertyIdentity) (a b : DeclarationOccurrence) : Refs :=
  if a.algorithm.isNone && b.algorithm.isSome then
    rs.map fun r => if r.1 == d then (d, { a with algorithm := b.algorithm }) else r
  else rs

private theorem after_adopt {rs : Refs} {i j a} (b : DeclarationOccurrence)
    (h : rs.find? (fun r => r.1 == i) = some (j, a)) (d : PropertyIdentity) :
    current (adopt rs i a b) d =
      if i = d then a.algorithm.or b.algorithm else current rs d := by
  unfold adopt current
  split
  · rename_i hif
    have ha := Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp hif).1
    have hj : j = i := eq_of_beq (show (j == i) = true from List.find?_some (p := fun r : PropertyIdentity × DeclarationOccurrence => r.1 == i) h)
    subst j
    rw [List.find?_map]
    have same : (fun r : PropertyIdentity × DeclarationOccurrence => r.1 == d) ∘
        (fun r => if r.1 == i then (i, { a with algorithm := b.algorithm }) else r) =
        (fun r => r.1 == d) := by
      funext r
      simp only [Function.comp_apply]
      split
      · rename_i e; rw [eq_of_beq e]
      · rfl
    rw [same]
    by_cases he : i = d
    · subst d; simp [h, ha]
    · rw [ite_eq_right he]
      cases hf : rs.find? (fun r => r.1 == d) with
      | none => rfl
      | some r =>
        have hr : r.1 = d := eq_of_beq (show (r.1 == d) = true from List.find?_some (p := fun r : PropertyIdentity × DeclarationOccurrence => r.1 == d) hf)
        simp [hr, Ne.symm he]
  · rename_i hn
    split
    · rename_i he; subst d
      rw [h]
      cases ha : a.algorithm <;> cases hb : b.algorithm <;> simp_all
    · rfl

private def Real (a : Option Algorithm) := ∀ b, a = some b → b.isBuiltin = false
private def Fits (k : Option Bool) (a : Option Algorithm) := ∀ b, a = some b → kind b = k

/-- At each step agreement with the surviving reference gives agreement with both
    the previous reference and the current occurrence. -/
private theorem scan (d : PropertyIdentity) (xs : Levels) (rs : Refs)
    (hr : Real (current rs d)) (hx : ∀ x ∈ xs, Real x.algorithm)
    (h : declarationDifferencesIn.go rs xs = []) :
    ∃ k, Fits k (current rs d) ∧ ∀ x ∈ xs, x.identity? = some d → Fits k x.algorithm := by
  induction xs generalizing rs with
  | nil =>
    cases current rs d with
    | none => exact ⟨none, by simp [Fits]⟩
    | some a => exact ⟨kind a, by simp [Fits]⟩
  | cons b xs ih =>
    have rb := hx b List.mem_cons_self
    have step := fun (rs' : Refs) (hr' : Real (current rs' d)) =>
      ih rs' hr' (fun x h => hx x (List.mem_cons_of_mem _ h))
    rw [declarationDifferencesIn.go] at h
    cases hi : b.identity? with
    | none =>
      rw [hi] at h
      obtain ⟨k, hk, ht⟩ := step rs hr h
      exact ⟨k, hk, by simpa [hi] using ht⟩
    | some i =>
      rw [hi] at h
      dsimp only at h
      cases hf : rs.find? (fun r => r.1 == i) with
      | none =>
        rw [hf] at h
        have hc : current ((i, b) :: rs) d = if i = d then b.algorithm else current rs d := by
          by_cases he : i = d <;> simp [current, he]
        obtain ⟨k, hk, ht⟩ := step ((i,b) :: rs) (by rw [hc]; split <;> assumption) h
        rw [hc] at hk
        by_cases he : i = d
        · subst i
          exact ⟨k, by simp [current, hf, Fits], by simpa [hi] using And.intro (by simpa using hk : Fits k b.algorithm) ht⟩
        · exact ⟨k, by simpa [he] using hk, by simpa [hi, he] using ht⟩
      | some r =>
        obtain ⟨j,a⟩ := r
        rw [hf] at h
        dsimp only at h
        cases hd : declarationDifference? a b with
        | some field => rw [hd] at h; cases h
        | none =>
          rw [hd] at h
          have ha := after_adopt b hf d
          by_cases he : i = d
          · subst i
            have heq : current rs d = a.algorithm := by simp [current, hf]
            rw [heq] at hr ⊢
            rw [ite_eq_left rfl] at ha
            obtain ⟨k, hk, ht⟩ := step (adopt rs d a b) (by
              rw [ha]; cases ea : a.algorithm <;> simp_all [Real]) h
            rw [ha] at hk
            refine ⟨k, ?_, ?_⟩
            · intro alg halg
              exact hk alg (by rw [halg]; rfl)
            · intro x hm hxid
              rcases List.mem_cons.mp hm with rfl | hm
              · intro alg halg
                cases ea : a.algorithm with
                | none => exact hk alg (by rw [ea, halg]; rfl)
                | some prev =>
                  exact (comparison ea halg (hr _ ea) (rb _ halg) hd).symm.trans
                    (hk _ (by rw [ea]; rfl))
              · exact ht x hm hxid
          · rw [ite_eq_right he] at ha
            obtain ⟨k, hk, ht⟩ := step (adopt rs i a b) (ha.symm ▸ hr) h
            exact ⟨k, ha ▸ hk, by simpa [hi, he] using ht⟩

/-- The production collector includes the actual alias at its written site. The parent
    supplied by a later wiring can differ. The property's own storage slot plays no part. -/
def Written (e : Expr) (id : Option PropertyIdentity) (reference : Bool) : Prop :=
  ∃ p op pr t, DeclarationOccurrence.mk id (some (.alias p op pr t id reference)) op pr ∈
    declarationOccurrencesExpr (identified e)

theorem prepared_span {e} (he : AdmittedReceived e) :
    Span 0 ((identifyPropertyExpr e).run 0).2 (declarationOccurrencesExpr (identified e)) :=
  (numbered_expr e 0 {} ((hostTokenViolation_none_iff _).mp he.2.1).1).2

theorem Written.assigned {e id r} (h : Written e id r) (he : AdmittedReceived e) :
    (∃ d, PropertyIdentity.ownerDeclaration? id = some d ∧ id = some d) ∨
    ∃ i, id = some (.syntax i) ∧ 0 ≤ i ∧ i < ((identifyPropertyExpr e).run 0).2 := by
  obtain ⟨p, op, pr, t, hx⟩ := h
  exact (prepared_span he).ids _ hx rfl

/-- Any other written algorithm with this identity is an alias of the same kind.
    In particular an ordinary body produced by `aliasPropertyView` is a runtime
    observation, never a competing written declaration in the submitted tree. -/
theorem Written.agrees {e id r y a} (h : Written e id r) (he : AdmittedReceived e)
    (hy : y ∈ declarationOccurrencesExpr (identified e)) (hd : y.declaration = id)
    (ha : y.algorithm = some a) : some r = kind a := by
  have hi := h.assigned he
  obtain ⟨p, op, pr, t, hx⟩ := h
  have span := prepared_span he
  rcases hi with ⟨d,hi,_⟩ | ⟨i,hi,_⟩
  · obtain ⟨k, _, hk⟩ := scan d _ [] (by simp [Real, current]) span.real (no_differences he.2.2.1)
    have hy' : y.identity? = some d := by rw [DeclarationOccurrence.identity?, hd]; exact hi
    exact (hk _ hx hi _ rfl).trans (hk _ hy hy' _ ha).symm
  · exact span.fresh _ hx _ hy i hi (hd.trans hi) _ _ rfl ha

theorem Written.unique {e id r r'} (h : Written e id r) (h' : Written e id r') (he : AdmittedReceived e) :
    r = r' := by
  obtain ⟨_, _, _, _, hy⟩ := h'
  exact Option.some.inj (h.agrees he hy rfl rfl)

end KatLang.AliasPreparation
