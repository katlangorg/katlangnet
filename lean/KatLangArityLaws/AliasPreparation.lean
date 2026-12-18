import KatLangArityLaws.AdmittedSet

open KatLang KatLang.AdmittedSet

/-!
# Alias kind at the public admission boundary (E-20)

The declaration scan compares shared and module identities. `preparedAlgorithmIdentity`
also preserves a host token, which the host scan rejects on an algorithm. Missing, syntax
and runtime slots get new syntax numbers. Track the half-open interval used by each
subtree, together with the host scan on its result. Repeated subtrees are visited at
each occurrence. A scope slot by itself makes no claim to an algorithm number.
-/

namespace KatLang.AliasPreparation

abbrev Levels := List DeclarationOccurrence
abbrev Scan := StateM HostProvenanceScan Unit

/-- Distinguish both alias kinds from other algorithms. -/
def kind : Algorithm → Option Bool
  | .alias _ _ _ _ _ r => some r
  | _ => none

/-- Only algorithm occurrences are numbered. In particular a host scope can have an
    arbitrary identity slot without claiming a fresh algorithm number. -/
structure Span (lo hi : Nat) (xs : Levels) : Prop where
  le : lo ≤ hi
  real : ∀ x ∈ xs, ∀ a, x.algorithm = some a → a.isBuiltin = false
  ids : ∀ x ∈ xs, x.algorithm.isSome →
    (∃ d, x.identity? = some d ∧ x.declaration = some d) ∨
    ∃ i, x.declaration = some (.syntax i) ∧ lo ≤ i ∧ i < hi
  fresh : ∀ x ∈ xs, ∀ y ∈ xs, ∀ i, x.declaration = some (.syntax i) →
    y.declaration = some (.syntax i) → ∀ a b, x.algorithm = some a → y.algorithm = some b → kind a = kind b

private theorem index_in {l h xs} (p : Span l h xs) {x : DeclarationOccurrence} (hx : x ∈ xs)
    {i} (hd : x.declaration = some (.syntax i)) {a} (ha : x.algorithm = some a) : l ≤ i ∧ i < h := by
  rcases p.ids x hx (by simp [ha]) with ⟨d, he, _⟩ | ⟨j, hj, hj'⟩
  · simp [DeclarationOccurrence.identity?, hd, PropertyIdentity.ownerDeclaration?] at he
  · cases hd.symm.trans hj
    exact hj'

theorem Span.append {l m h xs ys} (p : Span l m xs) (q : Span m h ys) : Span l h (xs ++ ys) := by
  refine ⟨Nat.le_trans p.le q.le, ?_, ?_, ?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (p.real x) (q.real x)
  · intro x hx ha
    rcases List.mem_append.mp hx with hx | hx
    · exact (p.ids x hx ha).imp_right fun ⟨i, hd, hl, hm⟩ => ⟨i, hd, hl, Nat.lt_of_lt_of_le hm q.le⟩
    · exact (q.ids x hx ha).imp_right fun ⟨i, hd, hm, hh⟩ => ⟨i, hd, Nat.le_trans p.le hm, hh⟩
  · intro x hx y hy i dx dy a b ha hb
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact p.fresh x hx y hy i dx dy a b ha hb
    · exact absurd (index_in p hx dx ha).2 (Nat.not_lt.mpr (index_in q hy dy hb).1)
    · exact absurd (index_in p hy dy hb).2 (Nat.not_lt.mpr (index_in q hx dx ha).1)
    · exact q.fresh x hx y hy i dx dy a b ha hb

/-- A clean final host scan implies both a clean entry and the interval facts. -/
def Checked (l h : Nat) (xs : Levels) (scan : Scan) : Prop :=
  ∀ s, (scan.run s).2.misplaced = false → s.misplaced = false ∧ Span l h xs

theorem Checked.seq {l m h xs ys} {f g : Scan} (p : Checked l m xs f) (q : Checked m h ys g) :
    Checked l h (xs ++ ys) (do f; g) := by
  intro s hs
  obtain ⟨ht, hq⟩ := q (f.run s).2 hs
  exact ⟨(p s ht).1, (p s ht).2.append hq⟩

private theorem Checked.rotate {l h xs ys f} (p : Checked l h (xs ++ ys) f) :
    Checked l h (ys ++ xs) f := by
  intro s hs
  obtain ⟨ht, hz⟩ := p s hs
  have move : ∀ x, x ∈ ys ++ xs → x ∈ xs ++ ys := fun _ hx =>
    List.mem_append.mpr (List.mem_append.mp hx).symm
  exact ⟨ht, hz.le, fun x hx => hz.real x (move x hx), fun x hx => hz.ids x (move x hx),
    fun x hx y hy => hz.fresh x (move x hx) y (move y hy)⟩

private theorem unchanged {n} : Checked n n [] (pure ()) :=
  fun _ hs => ⟨hs, Nat.le_refl _, by simp, by simp, by simp⟩

private theorem checked_head (n : Nat) (id : Option PropertyIdentity) (a : Algorithm)
    (op : List Expr) (pr : List PropDef) (ha : a.isBuiltin = false)
    (hd : a.declarationId = some (preparedAlgorithmIdentity id n).1) :
    Checked n (preparedAlgorithmIdentity id n).2 [⟨a.declarationId, some a, op, pr⟩]
      (do if (PropertyIdentity.hostToken? a.declarationId).isSome then
            modify fun s => { s with misplaced := true }) := by
  intro s hs
  rw [hd] at hs ⊢
  split at hs
  · cases hs
  · rename_i h
    refine ⟨hs, ?_, by simpa using ha, ?_, ?_⟩
    · cases id with
      | none => exact Nat.le_succ _
      | some d => cases d <;> simp [preparedAlgorithmIdentity]
    · simp only [List.mem_singleton, forall_eq, Option.isSome_some, forall_const,
        DeclarationOccurrence.identity?]
      cases id with
      | none => exact .inr ⟨n, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
      | some d =>
        cases d <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr ⟨n, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
                          | exact absurd rfl h
    · simp

private theorem checked_level (n : Nat) (p : ScopeCtx) (d : Option PropertyIdentity) (op : List Expr) (pr : List PropDef) :
    Checked n n [⟨d, none, op, pr⟩]
      (do if let some k := PropertyIdentity.hostToken? d then
            modify (HostProvenanceScan.level p k)) := by
  intro s hs
  refine ⟨?_, Nat.le_refl _, by simp, by simp, by simp⟩
  split at hs
  · rename_i k _
    change (HostProvenanceScan.level p k s).misplaced = false at hs
    cases p
    simp only [HostProvenanceScan.level] at hs
    split at hs <;> (try split at hs) <;> simp_all
  · exact hs

private theorem checked_prop (n : Nat) (id : Option PropertyIdentity) :
    Checked n (preparedPropertyIdentity id n).2 []
      (do if (PropertyIdentity.hostToken? (some (preparedPropertyIdentity id n).1)).isSome then
            modify fun s => { s with misplaced := true }) := by
  intro s hs
  split at hs
  · cases hs
  · refine ⟨hs, ?_, by simp, by simp, by simp⟩
    cases id with
    | none => exact Nat.le_succ _
    | some d => cases d <;> simp [preparedPropertyIdentity]

/-- A specification of the actual identification action at any incoming counter. -/
def Numbered {α : Type} (m : StateM Nat α) (levels : α → Levels) (scan : α → Scan) :=
  ∀ n, Checked n (m.run n).2 (levels (m.run n).1) (scan (m.run n).1)

private theorem numbered_list {α : Type} (f : α → StateM Nat α) (levels : α → Levels)
    (scan : α → Scan) (xs : List α) (ih : ∀ x ∈ xs, Numbered (f x) levels scan) :
    Numbered (xs.mapM f) (List.flatMap levels) (fun ys => ys.forM scan) := by
  intro n
  induction xs generalizing n with
  | nil => rw [List.mapM_nil]; exact unchanged
  | cons x xs h =>
    rw [List.mapM_cons]
    exact (ih x List.mem_cons_self n).seq (h (fun y hy => ih y (List.mem_cons_of_mem _ hy)) ((f x).run n).2)

theorem flat_attach {α β} (xs : List α) (f : α → List β) :
    (xs.attach.flatMap fun x => f x.val) = xs.flatMap f := by
  rw [List.flatMap_subtype (g := f) (by intros; rfl), List.unattach_attach]

theorem flat_field {α β γ} (xs : List α) (f : β → List γ) (g : α → β) :
    (xs.attach.flatMap fun x => f (g x.val)) = xs.flatMap (fun x => f (g x)) :=
  flat_attach xs (fun x => f (g x))

private theorem run_bind {α β} (m : StateM Nat α) (f : α → StateM Nat β) (n) :
    (m >>= f).run n = (f (m.run n).1).run (m.run n).2 := rfl
private theorem run_pure {α} (x : α) (n) : (pure x : StateM Nat α).run n = (x, n) := rfl
private theorem run_map {α β} (f : α → β) (m : StateM Nat α) (n) :
    (f <$> m).run n = (f (m.run n).1, (m.run n).2) := rfl
private theorem run_next {α} (f : Nat → α × Nat) (n) : (modifyGet f : StateM Nat α).run n = f n := rfl

private abbrev exprs (xs : List Expr)
    (ih : ∀ x ∈ xs, Numbered (identifyPropertyExpr x) declarationOccurrencesExpr scanHostProvenanceExpr) :=
  numbered_list identifyPropertyExpr declarationOccurrencesExpr scanHostProvenanceExpr xs ih

private abbrev props (xs : List PropDef)
    (ih : ∀ x ∈ xs, Numbered (identifyPropertyDefinition x)
      (fun p => declarationOccurrencesAlgorithm p.alg) scanHostProvenanceProperty) :=
  numbered_list identifyPropertyDefinition (fun p => declarationOccurrencesAlgorithm p.alg)
    scanHostProvenanceProperty xs ih

private abbrev branches (xs : List CondBranch)
    (ih : ∀ x ∈ xs, Numbered (identifyPropertyAlgorithm x.body)
      declarationOccurrencesAlgorithm scanHostProvenanceAlgorithm) :=
  numbered_list (fun b : CondBranch => do return { b with body := ← identifyPropertyAlgorithm b.body })
    (fun b => declarationOccurrencesAlgorithm b.body) (fun b => scanHostProvenanceAlgorithm b.body)
    xs (fun b hb n => ih b hb n)

private abbrev links (xs : List ComparisonLink)
    (ih : ∀ x ∈ xs, Numbered (identifyPropertyExpr x.operand)
      declarationOccurrencesExpr scanHostProvenanceExpr) :=
  numbered_list (fun b : ComparisonLink => do return { b with operand := ← identifyPropertyExpr b.operand })
    (fun b => declarationOccurrencesExpr b.operand) (fun b => scanHostProvenanceExpr b.operand)
    xs (fun b hb n => ih b hb n)

open ValidationFrame

private theorem Checked.body {l m h xs ys f g} (p : Checked l m xs f) (q : Checked m h ys g) :
    Checked l h (ys ++ xs) (do f; g) := (p.seq q).rotate

private theorem flag_seq (b : Bool) (g : Scan) :
    (if b then do modify fun s => { s with misplaced := true }; g else g : Scan) =
      (do (if b then modify fun s => { s with misplaced := true } else pure ()); g : Scan) := by
  cases b <;> rfl

private theorem scan_scope (p : ScopeCtx) :
    scanHostProvenanceScope p = (match p with
    | .mk parent _ op pr out bs _ id => do
      (if let some k := PropertyIdentity.hostToken? id then modify (HostProvenanceScan.level p k)
       else pure ())
      parent.forM scanHostProvenanceScope
      op.forM scanHostProvenanceExpr
      pr.forM scanHostProvenanceProperty
      out.forM scanHostProvenanceExpr
      bs.forM (scanHostProvenanceAlgorithm ·.body) : Scan) := by
  rw [scanHostProvenanceScope_equation]
  cases p with
  | mk _ _ _ _ _ _ _ id => dsimp only; cases PropertyIdentity.hostToken? id <;> rfl

-- Leave the induction hypotheses as functions until the preceding counter is determined.
set_option hygiene false in
local macro "number_children" : tactic => `(tactic|
  repeat (first
    | exact unchanged
    | exact ihE _ (by validation_decreasing) _
    | exact ihA _ (by validation_decreasing) _
    | exact ihS _ (by validation_decreasing) _
    | exact exprs _ (fun x hx => ihE x (by validation_decreasing)) _
    | exact props _ (fun x hx => ihP x (by validation_decreasing)) _
    | exact branches _ (fun x hx => ihA x.body (by validation_decreasing)) _
    | exact links _ (fun x hx => ihE x.operand (by validation_decreasing)) _
    | apply Checked.seq))

set_option maxHeartbeats 800000 in
mutual
theorem numbered_expr (e : Expr) :
    Numbered (identifyPropertyExpr e) declarationOccurrencesExpr scanHostProvenanceExpr := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) => numbered_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) => numbered_algorithm x
  intro n
  rw [identifyPropertyExpr.eq_def]
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals simp only [run_bind, run_pure, run_map]
  all_goals rw [declarationOccurrencesExpr.eq_def, scanHostProvenanceExpr_equation]
  all_goals try simp only [Option.getD, flat_attach, flat_field, List.append_assoc]
  all_goals number_children
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)

theorem numbered_algorithm (a : Algorithm) :
    Numbered (identifyPropertyAlgorithm a) declarationOccurrencesAlgorithm scanHostProvenanceAlgorithm := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) => numbered_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) => numbered_algorithm x
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf a) => numbered_scope x
  have ihP := fun (x : PropDef) (_ : sizeOf x < sizeOf a) => numbered_property x
  intro n
  rw [identifyPropertyAlgorithm]
  cases a
  case builtin => simp only [run_bind, run_next, run_pure, declarationOccurrencesAlgorithm,
    scanHostProvenanceAlgorithm_equation]; exact fun _ h => ⟨h, Nat.le_succ _, by simp, by simp, by simp⟩
  all_goals cases ‹Option ScopeCtx›
  all_goals simp only [run_bind, run_pure, run_next, run_map]
  all_goals rw [declarationOccurrencesAlgorithm, scanHostProvenanceAlgorithm_equation]
  all_goals simp only [flat_attach, flat_field, flag_seq]
  all_goals refine Checked.seq (checked_head n _ _ _ _ rfl rfl) ?_
  all_goals apply Checked.body
  all_goals try simp only [List.append_assoc]
  all_goals number_children
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

theorem numbered_scope (p : ScopeCtx) :
    Numbered (identifyPropertyScope p) declarationOccurrencesScope scanHostProvenanceScope := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf p) => numbered_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf p) => numbered_algorithm x
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf p) => numbered_scope x
  have ihP := fun (x : PropDef) (_ : sizeOf x < sizeOf p) => numbered_property x
  intro n
  cases p
  cases ‹Option ScopeCtx›
  all_goals rw [identifyPropertyScope]
  all_goals simp only [run_bind, run_pure, run_map]
  all_goals rw [declarationOccurrencesScope, scan_scope]
  all_goals simp only [flat_attach, flat_field]
  all_goals refine Checked.seq (checked_level n _ _ _ _) ?_
  all_goals apply Checked.body
  all_goals try simp only [List.append_assoc]
  all_goals number_children
termination_by sizeOf p
decreasing_by all_goals (simp_wf; assumption)

theorem numbered_property (p : PropDef) :
    Numbered (identifyPropertyDefinition p) (fun q => declarationOccurrencesAlgorithm q.alg)
      scanHostProvenanceProperty := by
  intro n
  rw [identifyPropertyDefinition]
  simp only [run_bind, run_pure, run_next, scanHostProvenanceProperty_equation, flag_seq]
  exact (checked_prop n p.identity).seq (numbered_algorithm p.alg _)
termination_by sizeOf p
decreasing_by exact PropDef.sizeOf_alg_lt _
end

end KatLang.AliasPreparation
