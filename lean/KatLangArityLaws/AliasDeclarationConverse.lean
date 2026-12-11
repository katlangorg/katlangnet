import KatLangArityLaws.FormerDeclarationRules
import KatLangArityLaws.HostScopeIdentity

open KatLang KatLang.EvaluatorCore KatLang.ValidationFrame KatLang.RepeatedNameLaws KatLang.FormerDeclarationRules

/-!
# FWD-03: the converse of the alias declaration rule

`AdmittedSet` § 5 proved that the alias declaration rule never refuses spuriously
(`aliasDeclarationConflictGo_sound`, `aliasDeclarationConflictIn_sound`): a reported pair is the
written targets of two scanned occurrences that share a binding and whose targets disagree. This
module proves the CONVERSE — a disagreeing pair is found — and which pair the scan reports.

The rule is the approved one only (owner decision of 2026-12-04, option B): within one declaring
context, one alias declaration identity names one WRITTEN target, where "written target" is
`aliasTargetsAgree` exactly as defined (the printed `Expr.writtenTargetView`). Nothing here widens
it to a semantic notion of target equality, and nothing here changes the rule.

* **Agreement and the binding relation** (§ 1). `aliasTargetsAgree` is an equivalence
  (`agree_refl`, `agree_symm`, `agree_trans`); equal written target views agree
  (`agree_of_view_eq`), the kernel-checkable direction. `AliasDeclarationOccurrence.sameBinding`
  is reflexive and symmetric everywhere (`sameBinding_refl`, `sameBinding_symm`). Two occurrences
  are in ONE DECLARING CONTEXT (`OneContext`) when they carry one callable declaration (views
  erased) under one declaring chain; such occurrences share a binding (`OneContext.sameBinding`)
  and are indistinguishable to the relation (`OneContext.sameBinding_right`).
* **The scan's memory** (§ 2). `remembered` is the scan's accumulator after a conflict-free
  prefix (`go_append_of_none`); a conflict in a prefix is the conflict of every extension
  (`go_append_of_some`). The remembered occurrences come from the input, keep the earlier memory
  and never share a binding with each other (`remembered_pairwise`).
* **The converse in one declaring context, unconditionally** (§ 3). If `a` is the first
  occurrence that shares a binding with `a` and a later `b` in `a`'s declaring context has a
  disagreeing target, the scan reports a conflict (`conflictIn_context`); if nothing before `b`
  conflicts, it reports exactly `(a.target, b.target)` (`conflictIn_context_exact`). The first
  occurrence of a declaration identity in traversal order always qualifies
  (`sameBinding_of_declaration_ne`, `conflictIn_first_declaration`).
* **The full converse on the transitivity domain** (§ 4). On an occurrence list where
  `sameBinding` is transitive (`BindingTransitive`; for instance when binding-sharing
  occurrences have one declaration-id presence profile, `bindingTransitive_of_profiles`, the
  domain of `RepeatedNameLaws.same_identity_trans`), every binding-sharing pair with disagreeing
  targets is found (`conflictIn_ne_none_of_pair`), so the scan finds nothing EXACTLY when every
  binding-sharing pair agrees (`conflictIn_none_iff`).
* **Traversal order** (§ 5). On that domain the scan reports the FIRST occurrence (in traversal
  order) that disagrees with an earlier binding-sharing occurrence, paired with the FIRST
  occurrence of that binding — the earlier written target first (`conflictIn_first_conflict`).
* **Through the expression and the public run** (§ 6). The same statements for
  `aliasDeclarationConflictExpr?` over `aliasOccurrencesExpr e preludeAlg.asScopeCtx false`, the
  input traversal (own occurrence, opens, properties, rows or target, host parent scope).
  `conflictExpr_context_pair` takes any two disagreeing occurrences when the matching
  occurrences share their parent. Other declarations and disjoint levels may occur anywhere.
  For occurrences under one declaring chain, `conflictExpr_one_level_iff` characterizes all pairs
  by callable declaration alone, without a first-occurrence or transitivity premise. The results for
  the public run, which refuses with its entry state (`public_refused_context`,
  `public_refused_first_conflict`, the latter for a received program that holds no activated host
  level), use the traversal of the identified expression.
* **Controls** (§ 7). Occurrences under distinct identified declaring levels, distinct
  activations or distinct declarations never pair, whatever their targets
  (`sameBinding_distinct_levels`, `sameBinding_distinct_activations`,
  `conflictIn_pair_none_of_unrelated`); traversal order decides between contexts and within one
  (`order_first_pair_wins`, `order_interleaved_contexts`, `order_reports_first_written_target`).
* **The written target view** (§ 8). Kernel facts: a block is its callable declaration (body,
  kind, parent wiring and owned view erased, `agree_blocks_of_declaration`), a builtin its tag, a
  leaf itself. DISAGREEMENT needs the printed views, which the kernel cannot evaluate (`reprStr`
  stops in `Std.Format.prettyM`), so every disagreement below is an interpreter `#guard`, never a
  theorem; the theorems take disagreement as a hypothesis.

What is NOT proved: transitivity of `sameBinding` outside its domain. There the declaring-scope
comparison falls back to comparing printed declarations of differently shaped levels, which no
kernel fact relates; § 3 needs no transitivity, § 4 and § 5 assume it. The Lean scan looks up the
NEWEST remembered binding-sharing occurrence, the replaced rule's C# scan the
OLDEST; remembered occurrences never share a binding with each other (`remembered_pairwise`), so
on the transitivity domain at most one remembered occurrence matches and the two lookups agree.
The cross-engine evidence is the generated HP-34 and HP-36 rows of
`CoreTests/HostParentDifferential.lean`; the C#-only and encoder-refused inputs are listed in
`docs/design/language-rules/ownership-and-lookup.md` (FWD-03).
-/

/-! Since the owner decision of 2026-12-10, option B-2, the check this module calls current is the
check of `70429f81`, kept as `viewAdmittingCheckProgramAdmission` with its entries, prefix and run
(`FormerDeclarationRules` § 3): the one declaration rule replaced six of its rules, and no statement
here relates the two. -/

namespace KatLang.AliasDeclarationConverse

open KatLang.AdmittedSet

/-- The scan with its memory (`aliasDeclarationConflictIn?.go`). -/
local notation "scan" => aliasDeclarationConflictIn?.go

/-! ## 1. Agreement and the binding relation -/

theorem agree_refl (e : Expr) : aliasTargetsAgree e e = true := by
  simp [aliasTargetsAgree]

theorem agree_symm (x y : Expr) : aliasTargetsAgree x y = aliasTargetsAgree y x := by
  unfold aliasTargetsAgree; exact beq_comm_of_lawful _ _

theorem agree_trans {x y z : Expr} (h1 : aliasTargetsAgree x y = true) (h2 : aliasTargetsAgree y z = true) :
    aliasTargetsAgree x z = true := by
  simp only [aliasTargetsAgree, beq_iff_eq] at h1 h2 ⊢
  exact h1.trans h2

/-- Agreement is equality of the printed written target views. -/
theorem agree_iff (x y : Expr) :
    aliasTargetsAgree x y = true ↔ reprStr x.writtenTargetView = reprStr y.writtenTargetView := by
  simp [aliasTargetsAgree]

/-- Equal written target views agree: the direction the kernel can check. The converse would need
    the printer to be injective, which no kernel fact provides. -/
theorem agree_of_view_eq {x y : Expr} (h : x.writtenTargetView = y.writtenTargetView) :
    aliasTargetsAgree x y = true := by
  simp [aliasTargetsAgree, h]

/-! ### The declaring-scope comparison of `70429f81`

`AliasDeclarationOccurrence.sameBinding` reads the comparison as it stood at `70429f81`
(`viewRetainingSameDeclaringScope`, kept in `FormerDeclarationRules.lean` when the one declaration rule
made the production comparison read every view of a declaration as that declaration). Its reflexivity,
symmetry and transitivity on one presence profile are the proofs `RepeatedNameLaws` gave at that
commit, over the kept copy. -/

theorem viewRetaining_same_declaring_scope_refl : ∀ s : ScopeCtx, viewRetainingSameDeclaringScope s s = true
  | .mk p _ _ _ _ _ _ (some _) => by
      cases p with
      | none => simp [viewRetainingSameDeclaringScope]
      | some q => simp [viewRetainingSameDeclaringScope, viewRetaining_same_declaring_scope_refl q]
  | .mk p _ _ _ _ _ _ none => by cases p <;> simp [viewRetainingSameDeclaringScope]

theorem viewRetaining_same_declaring_scope_symm : ∀ l r : ScopeCtx,
    viewRetainingSameDeclaringScope l r = viewRetainingSameDeclaringScope r l
  | .mk lp lps _ _ _ _ _ (some a), .mk rp rps _ _ _ _ _ (some b) => by
      rcases lp with _ | p <;> rcases rp with _ | q
      · simp only [viewRetainingSameDeclaringScope]; rw [beq_comm_of_lawful a b, beq_comm_of_lawful lps rps]
      · simp [viewRetainingSameDeclaringScope]
      · simp [viewRetainingSameDeclaringScope]
      · simp only [viewRetainingSameDeclaringScope]
        rw [beq_comm_of_lawful a b, beq_comm_of_lawful lps rps, viewRetaining_same_declaring_scope_symm p q]
  | .mk lp _ _ _ _ _ _ none, .mk rp _ _ _ _ _ _ rid => by
      rcases lp with _ | p <;> rcases rp with _ | q <;> rcases rid with _ | b <;>
        simp only [viewRetainingSameDeclaringScope] <;> exact beq_comm_of_lawful _ _
  | .mk lp _ _ _ _ _ _ (some a), .mk rp _ _ _ _ _ _ none => by
      rcases lp with _ | p <;> rcases rp with _ | q <;>
        simp only [viewRetainingSameDeclaringScope] <;> exact beq_comm_of_lawful _ _

theorem viewRetaining_same_declaring_scope_trans : ∀ x y z : ScopeCtx,
    idProfile x = idProfile y → idProfile y = idProfile z →
    viewRetainingSameDeclaringScope x y = true → viewRetainingSameDeclaringScope y z = true →
      viewRetainingSameDeclaringScope x z = true
  | .mk xp xps _ _ _ _ _ xid, .mk yp yps _ _ _ _ _ yid, .mk zp zps _ _ _ _ _ zid => by
      intro hxy hyz h1 h2
      rcases xid with _ | a <;> rcases yid with _ | b <;> rcases zid with _ | c <;>
        rcases xp with _ | p <;> rcases yp with _ | q <;> rcases zp with _ | r <;>
        simp only [idProfile, List.cons.injEq, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
          List.nil_eq, and_true] at hxy hyz <;>
        simp only [viewRetainingSameDeclaringScope, Bool.and_eq_true, beq_iff_eq, and_true,
          Bool.false_eq_true, and_false] at h1 h2 ⊢
      all_goals first
        | exact h1.trans h2
        | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        | exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩,
            viewRetaining_same_declaring_scope_trans p q r hxy hyz h1.2 h2.2⟩

theorem viewRetaining_same_parent_refl (p : Option ScopeCtx) : viewRetainingSameParent p p = true := by
  cases p <;> simp [viewRetainingSameParent, viewRetaining_same_declaring_scope_refl]

theorem viewRetaining_same_parent_symm (p q : Option ScopeCtx) :
    viewRetainingSameParent p q = viewRetainingSameParent q p := by
  cases p <;> cases q <;> simp [viewRetainingSameParent, viewRetaining_same_declaring_scope_symm]

theorem viewRetaining_same_parent_trans (p q r : Option ScopeCtx)
    (h1 : p.map idProfile = q.map idProfile) (h2 : q.map idProfile = r.map idProfile)
    (hpq : viewRetainingSameParent p q = true) (hqr : viewRetainingSameParent q r = true) :
    viewRetainingSameParent p r = true := by
  rcases p with _ | p <;> rcases q with _ | q <;> rcases r with _ | r <;>
    simp_all [viewRetainingSameParent]
  exact viewRetaining_same_declaring_scope_trans p q r (h1.trans h2.symm) h2 hpq hqr

/-- The comparison of two non-builtin algorithms (`RepeatedNameLaws.identityCore` at `70429f81`). -/
def viewRetainingIdentityCore (a b : Algorithm) : Bool :=
  PropertyIdentity.callableDeclaration a.declarationId == PropertyIdentity.callableDeclaration b.declarationId &&
    viewRetainingSameParent a.parent b.parent &&
    compatibleActivations a.parent b.parent && compatibleActivations b.parent a.parent

theorem viewRetaining_same_identity_eq (a b : Algorithm) :
    viewRetainingSameRepeatedCallableIdentity a b =
      match asBuiltin? a, asBuiltin? b with
      | some x, some y => x == y
      | none, none => viewRetainingIdentityCore a b
      | _, _ => false := by
  cases a <;> cases b <;> rfl

theorem viewRetaining_identity_core_refl (a : Algorithm) : viewRetainingIdentityCore a a = true := by
  simp [viewRetainingIdentityCore, viewRetaining_same_parent_refl, compatible_activations_refl]

theorem viewRetaining_identity_core_symm (a b : Algorithm) :
    viewRetainingIdentityCore a b = viewRetainingIdentityCore b a := by
  simp only [viewRetainingIdentityCore]
  rw [beq_comm_of_lawful (PropertyIdentity.callableDeclaration a.declarationId),
    viewRetaining_same_parent_symm a.parent]
  cases compatibleActivations a.parent b.parent <;> cases compatibleActivations b.parent a.parent <;>
    simp

theorem viewRetaining_identity_core_trans (a b c : Algorithm)
    (h1 : parentProfile a = parentProfile b) (h2 : parentProfile b = parentProfile c)
    (hab : viewRetainingIdentityCore a b = true) (hbc : viewRetainingIdentityCore b c = true) :
    viewRetainingIdentityCore a c = true := by
  simp only [viewRetainingIdentityCore, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
  obtain ⟨⟨⟨d1, s1⟩, c1⟩, c1'⟩ := hab
  obtain ⟨⟨⟨d2, s2⟩, c2⟩, c2'⟩ := hbc
  have e1 := (compatible_activations_both_iff a.parent b.parent).mp ⟨c1, c1'⟩
  have e2 := (compatible_activations_both_iff b.parent c.parent).mp ⟨c2, c2'⟩
  have e := (compatible_activations_both_iff a.parent c.parent).mpr (e1.trans e2)
  exact ⟨⟨⟨d1.trans d2, viewRetaining_same_parent_trans _ _ _ h1 h2 s1 s2⟩, e.1⟩, e.2⟩

theorem viewRetaining_same_identity_refl (a : Algorithm) :
    viewRetainingSameRepeatedCallableIdentity a a = true := by
  rw [viewRetaining_same_identity_eq]
  cases h : asBuiltin? a <;> simp [viewRetaining_identity_core_refl]

theorem viewRetaining_same_identity_symm (a b : Algorithm) :
    viewRetainingSameRepeatedCallableIdentity a b = viewRetainingSameRepeatedCallableIdentity b a := by
  rw [viewRetaining_same_identity_eq, viewRetaining_same_identity_eq]
  cases asBuiltin? a <;> cases asBuiltin? b <;> simp [viewRetaining_identity_core_symm, beq_comm_of_lawful]

theorem viewRetaining_same_identity_trans (a b c : Algorithm)
    (h1 : parentProfile a = parentProfile b) (h2 : parentProfile b = parentProfile c)
    (hab : viewRetainingSameRepeatedCallableIdentity a b = true)
    (hbc : viewRetainingSameRepeatedCallableIdentity b c = true) :
    viewRetainingSameRepeatedCallableIdentity a c = true := by
  rw [viewRetaining_same_identity_eq] at hab hbc ⊢
  cases ha : asBuiltin? a <;> cases hb : asBuiltin? b <;> cases hc : asBuiltin? c <;>
    simp_all [beq_iff_eq]
  exact viewRetaining_identity_core_trans a b c (h1.trans h2.symm) h2 hab hbc

theorem sameBinding_refl (a : AliasDeclarationOccurrence) : a.sameBinding a = true := by
  unfold AliasDeclarationOccurrence.sameBinding; exact viewRetaining_same_identity_refl _

theorem sameBinding_symm (a b : AliasDeclarationOccurrence) : a.sameBinding b = b.sameBinding a := by
  unfold AliasDeclarationOccurrence.sameBinding; exact viewRetaining_same_identity_symm _ _

/-- The binding relation of two occurrences, unfolded: one callable declaration (views erased),
    one declaring chain and compatible activations both ways. Targets take no part. -/
theorem sameBinding_eq (a b : AliasDeclarationOccurrence) :
    a.sameBinding b =
      (PropertyIdentity.callableDeclaration (some a.declaration) ==
          PropertyIdentity.callableDeclaration (some b.declaration) &&
        viewRetainingSameParent a.parent b.parent && compatibleActivations a.parent b.parent &&
        compatibleActivations b.parent a.parent) := by
  cases ha : a.parent <;> cases hb : b.parent <;>
    simp [AliasDeclarationOccurrence.sameBinding, AliasDeclarationOccurrence.binding,
      viewRetainingSameRepeatedCallableIdentity, Algorithm.declarationId, Algorithm.parent,
      viewRetainingSameParent, ha, hb]

/-- Two occurrences IN ONE DECLARING CONTEXT: one callable declaration identity (owned views
    erased, `PropertyIdentity.callableDeclaration`) wired under one declaring chain. -/
def OneContext (a b : AliasDeclarationOccurrence) : Prop :=
  PropertyIdentity.callableDeclaration (some a.declaration) =
      PropertyIdentity.callableDeclaration (some b.declaration) ∧
    a.parent = b.parent

/-- The relation cannot tell two occurrences of one declaring context apart. -/
theorem OneContext.sameBinding_right {a b : AliasDeclarationOccurrence} (h : OneContext a b)
    (x : AliasDeclarationOccurrence) : x.sameBinding a = x.sameBinding b := by
  rw [sameBinding_eq, sameBinding_eq, h.1, h.2]

theorem OneContext.sameBinding_left {a b : AliasDeclarationOccurrence} (h : OneContext a b)
    (x : AliasDeclarationOccurrence) : a.sameBinding x = b.sameBinding x := by
  rw [sameBinding_symm a, sameBinding_symm b, h.sameBinding_right]

/-- Two occurrences of one declaring context share a binding. -/
theorem OneContext.sameBinding {a b : AliasDeclarationOccurrence} (h : OneContext a b) :
    a.sameBinding b = true := by
  rw [← h.sameBinding_right a]; exact sameBinding_refl a

/-- Occurrences of different callable declarations never share a binding. -/
theorem sameBinding_of_declaration_ne {a b : AliasDeclarationOccurrence}
    (h : PropertyIdentity.callableDeclaration (some a.declaration) ≠
      PropertyIdentity.callableDeclaration (some b.declaration)) :
    a.sameBinding b = false := by
  rw [sameBinding_eq]
  have : (PropertyIdentity.callableDeclaration (some a.declaration) ==
      PropertyIdentity.callableDeclaration (some b.declaration)) = false := by
    simpa using h
  simp [this]

/-! ## 2. The scan's memory -/

/-- The occurrences the scan REMEMBERS after `seen` and a conflict-free `l`: every occurrence that
    shares a binding with no remembered one, newest first (the accumulator of
    `aliasDeclarationConflictIn?.go`). -/
def remembered : List AliasDeclarationOccurrence → List AliasDeclarationOccurrence →
    List AliasDeclarationOccurrence
  | seen, [] => seen
  | seen, b :: rest =>
      match seen.find? (fun a => a.sameBinding b) with
      | some _ => remembered seen rest
      | none => remembered (b :: seen) rest

theorem remembered_append (seen l₁ l₂ : List AliasDeclarationOccurrence) :
    remembered seen (l₁ ++ l₂) = remembered (remembered seen l₁) l₂ := by
  induction l₁ generalizing seen with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, remembered]
    cases seen.find? (fun a => a.sameBinding b) <;> exact ih _

/-- A conflict-free prefix leaves the scan of the rest with the prefix's memory. -/
theorem go_append_of_none {seen pre : List AliasDeclarationOccurrence} (rest : List AliasDeclarationOccurrence)
    (h : scan seen pre = none) : scan seen (pre ++ rest) = scan (remembered seen pre) rest := by
  induction pre generalizing seen with
  | nil => rfl
  | cons b pre ih =>
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | none =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      simp only [List.cons_append, aliasDeclarationConflictIn?.go, hf, remembered]
      exact ih h
    | some a =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      by_cases hagree : aliasTargetsAgree a.target b.target = true
      · simp only [hagree, ↓reduceIte] at h
        simp only [List.cons_append, aliasDeclarationConflictIn?.go, hf, hagree, ↓reduceIte, remembered]
        exact ih h
      · simp only [hagree] at h
        simp at h

/-- A conflict in a prefix is the conflict of every extension. -/
theorem go_append_of_some {seen pre : List AliasDeclarationOccurrence} {p : Expr × Expr}
    (rest : List AliasDeclarationOccurrence) (h : scan seen pre = some p) : scan seen (pre ++ rest) = some p := by
  induction pre generalizing seen with
  | nil => simp [aliasDeclarationConflictIn?.go] at h
  | cons b pre ih =>
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | none =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      simp only [List.cons_append, aliasDeclarationConflictIn?.go, hf]
      exact ih h
    | some a =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      by_cases hagree : aliasTargetsAgree a.target b.target = true
      · simp only [hagree, ↓reduceIte] at h
        simp only [List.cons_append, aliasDeclarationConflictIn?.go, hf, hagree, ↓reduceIte]
        exact ih h
      · simp only [hagree] at h
        simp only [List.cons_append, aliasDeclarationConflictIn?.go, hf, hagree]
        exact h

/-- A prefix of a conflict-free list is conflict-free. -/
theorem go_prefix_none {seen pre rest : List AliasDeclarationOccurrence}
    (h : scan seen (pre ++ rest) = none) : scan seen pre = none := by
  cases hp : scan seen pre with
  | none => rfl
  | some p => rw [go_append_of_some rest hp] at h; cases h

/-- The memory only grows. -/
theorem mem_remembered_of_mem_seen {seen : List AliasDeclarationOccurrence} {x : AliasDeclarationOccurrence}
    (l : List AliasDeclarationOccurrence) (hx : x ∈ seen) : x ∈ remembered seen l := by
  induction l generalizing seen with
  | nil => exact hx
  | cons b rest ih =>
    simp only [remembered]
    cases seen.find? (fun a => a.sameBinding b) with
    | some _ => exact ih hx
    | none => exact ih (List.mem_cons_of_mem _ hx)

/-- Everything remembered was remembered before or scanned. -/
theorem mem_of_mem_remembered {seen l : List AliasDeclarationOccurrence} {x : AliasDeclarationOccurrence}
    (hx : x ∈ remembered seen l) : x ∈ seen ∨ x ∈ l := by
  induction l generalizing seen with
  | nil => exact Or.inl hx
  | cons b rest ih =>
    simp only [remembered] at hx
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | some _ =>
      rw [hf] at hx
      rcases ih hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    | none =>
      rw [hf] at hx
      rcases ih hx with h | h
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr (h ▸ List.mem_cons_self)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Remembered occurrences never share a binding with each other. -/
theorem remembered_pairwise {seen : List AliasDeclarationOccurrence} (l : List AliasDeclarationOccurrence)
    (h : seen.Pairwise (fun x y => x.sameBinding y = false)) :
    (remembered seen l).Pairwise (fun x y => x.sameBinding y = false) := by
  induction l generalizing seen with
  | nil => exact h
  | cons b rest ih =>
    simp only [remembered]
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | some _ => exact ih h
    | none =>
      apply ih
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
      have hyb := List.find?_eq_none.1 hf y hy
      rw [sameBinding_symm]
      simpa using hyb

/-- In a list without binding-sharing pairs, two binding-sharing members are one occurrence. -/
theorem eq_of_pairwise {l : List AliasDeclarationOccurrence} {x y : AliasDeclarationOccurrence}
    (h : l.Pairwise (fun x y => x.sameBinding y = false)) (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x.sameBinding y = true) : x = y := by
  induction l with
  | nil => cases hx
  | cons c rest ih =>
    obtain ⟨hc, hrest⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 hx with hxc | hx'
    · rcases List.mem_cons.1 hy with hyc | hy'
      · rw [hxc, hyc]
      · rw [hxc, hc y hy'] at hxy; cases hxy
    · rcases List.mem_cons.1 hy with hyc | hy'
      · rw [hyc, sameBinding_symm, hc x hx'] at hxy; cases hxy
      · exact ih hrest hx' hy'

/-! ## 3. The converse in one declaring context

No transitivity is needed here: two occurrences of one declaring context are interchangeable for
the binding relation (`OneContext.sameBinding_right`), and the relation is symmetric. -/

/-- Once `a` is remembered, the scan's memory keeps the shape `N ++ a :: R`, where no occurrence of
    `N` shares a binding with an occurrence `b` of `a`'s declaring context. -/
theorem remembered_keeps_context {a b : AliasDeclarationOccurrence} (hctx : OneContext a b)
    (R : List AliasDeclarationOccurrence) :
    ∀ (mid N : List AliasDeclarationOccurrence), (∀ x ∈ N, x.sameBinding b = false) →
      ∃ N', remembered (N ++ a :: R) mid = N' ++ a :: R ∧ ∀ x ∈ N', x.sameBinding b = false := by
  intro mid
  induction mid with
  | nil => intro N hN; exact ⟨N, rfl, hN⟩
  | cons c rest ih =>
    intro N hN
    simp only [remembered]
    cases hf : (N ++ a :: R).find? (fun x => x.sameBinding c) with
    | some _ => exact ih N hN
    | none =>
      have hac : a.sameBinding c = false := by
        simpa using List.find?_eq_none.1 hf a (by simp)
      have hcb : c.sameBinding b = false := by
        rw [← hctx.sameBinding_right c, sameBinding_symm]; exact hac
      exact ih (c :: N) (by
        intro x hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact hcb
        · exact hN x hx)

/-- Reaching `b` with `a` remembered and nothing newer sharing its binding, the scan compares `b`
    with `a`. -/
theorem scan_reaches {a b : AliasDeclarationOccurrence} (hab : a.sameBinding b = true)
    (hdis : aliasTargetsAgree a.target b.target = false) {N R : List AliasDeclarationOccurrence}
    (hN : ∀ x ∈ N, x.sameBinding b = false) (post : List AliasDeclarationOccurrence) :
    scan (N ++ a :: R) (b :: post) = some (a.target, b.target) := by
  have hfind : (N ++ a :: R).find? (fun x => x.sameBinding b) = some a := by
    rw [List.find?_append, List.find?_eq_none.2 (fun x hx => by simp [hN x hx])]
    simp [hab]
  simp [aliasDeclarationConflictIn?.go, hfind, hdis]

/-- **THE CONVERSE IN ONE DECLARING CONTEXT, EXACT.** `a` is the first scanned occurrence that
    shares a binding with `a`, and a later `b` of `a`'s declaring context has a written target that
    disagrees. If nothing up to `a` and between `a` and `b` conflicts, the scan reports exactly `a`'s
    target and `b`'s, in this order. -/
theorem conflictIn_context_exact (pre mid post : List AliasDeclarationOccurrence)
    (a b : AliasDeclarationOccurrence) (hfirst : ∀ x ∈ pre, x.sameBinding a = false)
    (hctx : OneContext a b) (hdis : aliasTargetsAgree a.target b.target = false)
    (hclean : aliasDeclarationConflictIn? (pre ++ a :: mid) = none) :
    aliasDeclarationConflictIn? (pre ++ a :: mid ++ b :: post) = some (a.target, b.target) := by
  unfold aliasDeclarationConflictIn? at hclean ⊢
  rw [go_append_of_none _ hclean, remembered_append]
  have hRa : (remembered [] pre).find? (fun x => x.sameBinding a) = none :=
    List.find?_eq_none.2 (fun x hx => by
      rcases mem_of_mem_remembered hx with h | h
      · cases h
      · simp [hfirst x h])
  simp only [remembered, hRa]
  obtain ⟨N', hrem, hN'⟩ := remembered_keeps_context hctx (remembered [] pre) mid [] (by simp)
  rw [show remembered (a :: remembered [] pre) mid = N' ++ a :: remembered [] pre from hrem]
  exact scan_reaches hctx.sameBinding hdis hN' post

/-- **THE CONVERSE IN ONE DECLARING CONTEXT.** If `a` is the first scanned occurrence that shares a
    binding with `a`, every later occurrence of `a`'s declaring context with a disagreeing written
    target makes the scan report a conflict: this one, or an earlier one. -/
theorem conflictIn_context (pre mid post : List AliasDeclarationOccurrence)
    (a b : AliasDeclarationOccurrence) (hfirst : ∀ x ∈ pre, x.sameBinding a = false)
    (hctx : OneContext a b) (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictIn? (pre ++ a :: mid ++ b :: post) ≠ none := by
  cases hc : aliasDeclarationConflictIn? (pre ++ a :: mid) with
  | none => rw [conflictIn_context_exact pre mid post a b hfirst hctx hdis hc]; simp
  | some p =>
    unfold aliasDeclarationConflictIn? at hc ⊢
    rw [go_append_of_some (b :: post) hc]; simp

/-- The first occurrence of a declaration identity in traversal order shares a binding with no
    earlier occurrence, so every later occurrence of its declaring context with a disagreeing written
    target is reported (§ 3 needs nothing more). -/
theorem conflictIn_first_declaration (pre mid post : List AliasDeclarationOccurrence)
    (a b : AliasDeclarationOccurrence)
    (hfirst : ∀ x ∈ pre, PropertyIdentity.callableDeclaration (some x.declaration) ≠
      PropertyIdentity.callableDeclaration (some a.declaration))
    (hctx : OneContext a b) (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictIn? (pre ++ a :: mid ++ b :: post) ≠ none :=
  conflictIn_context pre mid post a b (fun x hx => sameBinding_of_declaration_ne (hfirst x hx)) hctx hdis

/-! ## 4. The full converse on the transitivity domain -/

/-- The TRANSITIVITY DOMAIN of the scan: `sameBinding` is transitive on the scanned occurrences.
    Reflexivity and symmetry hold everywhere (`sameBinding_refl`, `sameBinding_symm`). -/
def BindingTransitive (l : List AliasDeclarationOccurrence) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l,
    x.sameBinding y = true → y.sameBinding z = true → x.sameBinding z = true

/-- A sufficient condition: binding-sharing occurrences have declaring chains with one
    declaration-id presence profile (the domain of `RepeatedNameLaws.same_identity_trans` at
    `70429f81`, `viewRetaining_same_identity_trans` over the kept comparison). -/
theorem bindingTransitive_of_profiles {l : List AliasDeclarationOccurrence}
    (h : ∀ x ∈ l, ∀ y ∈ l, x.sameBinding y = true → x.parent.map idProfile = y.parent.map idProfile) :
    BindingTransitive l := by
  intro x hx y hy z hz hxy hyz
  exact viewRetaining_same_identity_trans x.binding y.binding z.binding (h x hx y hy hxy) (h y hy z hz hyz) hxy hyz

/-- In particular, occurrences whose declaring chains all have one profile. -/
theorem bindingTransitive_of_uniform_profile {l : List AliasDeclarationOccurrence} (p : Option (List Bool))
    (h : ∀ x ∈ l, x.parent.map idProfile = p) : BindingTransitive l :=
  bindingTransitive_of_profiles fun x hx y hy _ => (h x hx).trans (h y hy).symm

/-- The scan with memory `seen` finds a conflict when a binding-sharing pair with disagreeing targets
    is ahead of it — its first occurrence remembered or scanned first — provided the remembered
    binding-sharing occurrences agree and the relation is transitive on everything involved. -/
theorem go_ne_none_of_pair (P : AliasDeclarationOccurrence → Prop)
    (hT : ∀ x y z, P x → P y → P z →
      x.sameBinding y = true → y.sameBinding z = true → x.sameBinding z = true) :
    ∀ (l seen : List AliasDeclarationOccurrence) (a b : AliasDeclarationOccurrence),
      (∀ x ∈ seen, P x) → (∀ x ∈ l, P x) →
      (∀ x ∈ seen, ∀ y ∈ seen, x.sameBinding y = true → aliasTargetsAgree x.target y.target = true) →
      a.sameBinding b = true → aliasTargetsAgree a.target b.target = false →
      ((a ∈ seen ∧ b ∈ l) ∨ [a, b].Sublist l) →
      scan seen l ≠ none := by
  intro l
  induction l with
  | nil =>
    intro seen a b _ _ _ _ _ hpos
    rcases hpos with ⟨_, hb⟩ | hsub
    · cases hb
    · exact absurd (List.sublist_nil.1 hsub) (by simp)
  | cons c rest ih =>
    intro seen a b hs hl hI hab hdis hpos
    have hc : P c := hl c List.mem_cons_self
    have hrest : ∀ x ∈ rest, P x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hpos' : (a ∈ seen ∧ b = c) ∨ ((a ∈ seen ∨ a = c) ∧ b ∈ rest) ∨ [a, b].Sublist rest := by
      rcases hpos with ⟨ha, hb⟩ | hsub
      · rcases List.mem_cons.1 hb with hb | hb
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨Or.inl ha, hb⟩)
      · rcases List.sublist_cons_iff.1 hsub with hsub | ⟨r, hr, hsub⟩
        · exact Or.inr (Or.inr hsub)
        · simp only [List.cons.injEq] at hr
          obtain ⟨h1, h2⟩ := hr
          rw [← h2] at hsub
          exact Or.inr (Or.inl ⟨Or.inr h1, List.singleton_sublist.1 hsub⟩)
    cases hf : seen.find? (fun x => x.sameBinding c) with
    | some r =>
      have hr : r ∈ seen := List.mem_of_find?_eq_some hf
      have hrc : r.sameBinding c = true := by simpa using List.find?_some hf
      by_cases hagree : aliasTargetsAgree r.target c.target = true
      · have heq : scan seen (c :: rest) = scan seen rest := by
          simp only [aliasDeclarationConflictIn?.go, hf, hagree, ↓reduceIte]
        rw [heq]
        rcases hpos' with ⟨ha, hbc⟩ | ⟨hac, hb⟩ | hsub
        · exfalso
          rw [hbc] at hab hdis
          have har : a.sameBinding r = true :=
            hT a c r (hs a ha) hc (hs r hr) hab (by rw [sameBinding_symm]; exact hrc)
          have := agree_trans (hI a ha r hr har) hagree
          rw [hdis] at this; cases this
        · rcases hac with ha | hac
          · exact ih seen a b hs hrest hI hab hdis (Or.inl ⟨ha, hb⟩)
          · rw [hac] at hab hdis
            have hrb : r.sameBinding b = true := hT r c b (hs r hr) hc (hrest b hb) hrc hab
            have hrdis : aliasTargetsAgree r.target b.target = false := by
              cases h : aliasTargetsAgree r.target b.target
              · rfl
              · have := agree_trans (by rw [agree_symm]; exact hagree) h
                rw [hdis] at this; cases this
            exact ih seen r b hs hrest hI hrb hrdis (Or.inl ⟨hr, hb⟩)
        · exact ih seen a b hs hrest hI hab hdis (Or.inr hsub)
      · simp [aliasDeclarationConflictIn?.go, hf, hagree]
    | none =>
      have hnot : ∀ y ∈ seen, y.sameBinding c = false := fun y hy => by
        simpa using List.find?_eq_none.1 hf y hy
      have heq : scan seen (c :: rest) = scan (c :: seen) rest := by
        simp only [aliasDeclarationConflictIn?.go, hf]
      rw [heq]
      have hs' : ∀ x ∈ c :: seen, P x := fun x hx => by
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact hc
        · exact hs x hx
      have hI' : ∀ x ∈ c :: seen, ∀ y ∈ c :: seen,
          x.sameBinding y = true → aliasTargetsAgree x.target y.target = true := by
        intro x hx y hy hxy
        rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
        · rw [hx, hy]; exact agree_refl _
        · rw [hx, sameBinding_symm, hnot y hy] at hxy; cases hxy
        · rw [hy, hnot x hx] at hxy; cases hxy
        · exact hI x hx y hy hxy
      rcases hpos' with ⟨ha, hbc⟩ | ⟨hac, hb⟩ | hsub
      · rw [hbc, hnot a ha] at hab; cases hab
      · refine ih (c :: seen) a b hs' hrest hI' hab hdis (Or.inl ⟨?_, hb⟩)
        rcases hac with ha | hac
        · exact List.mem_cons_of_mem _ ha
        · rw [hac]; exact List.mem_cons_self
      · exact ih (c :: seen) a b hs' hrest hI' hab hdis (Or.inr hsub)

/-- **THE CONVERSE OF SOUNDNESS.** On the transitivity domain, two scanned occurrences that share a
    binding and whose written targets disagree make the scan report a conflict. -/
theorem conflictIn_ne_none_of_pair {l : List AliasDeclarationOccurrence} (hT : BindingTransitive l)
    {a b : AliasDeclarationOccurrence} (hsub : [a, b].Sublist l) (hab : a.sameBinding b = true)
    (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictIn? l ≠ none :=
  go_ne_none_of_pair (· ∈ l) (fun x y z hx hy hz => hT x hx y hy z hz) l [] a b
    (fun _ h => by cases h) (fun _ h => h) (fun _ h => by cases h) hab hdis (Or.inr hsub)

/-- Two different members of a list occur in one order or the other. -/
theorem pair_sublist_of_mem {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    [a, b].Sublist l ∨ [b, a].Sublist l := by
  induction l with
  | nil => cases ha
  | cons c rest ih =>
    rcases List.mem_cons.1 ha with hac | ha' <;> rcases List.mem_cons.1 hb with hbc | hb'
    · exact absurd (hac.trans hbc.symm) hne
    · left; rw [hac]; exact List.Sublist.cons_cons c (List.singleton_sublist.2 hb')
    · right; rw [hbc]; exact List.Sublist.cons_cons c (List.singleton_sublist.2 ha')
    · rcases ih ha' hb' with h | h
      · exact Or.inl (h.cons c)
      · exact Or.inr (h.cons c)

/-- **THE RULE'S EXACT CHARACTERIZATION ON THE TRANSITIVITY DOMAIN.** The scan finds no conflict
    exactly when every two scanned occurrences that share a binding have agreeing written targets.
    (`←` is soundness and needs no transitivity.) -/
theorem conflictIn_none_iff {l : List AliasDeclarationOccurrence} (hT : BindingTransitive l) :
    aliasDeclarationConflictIn? l = none ↔
      ∀ a ∈ l, ∀ b ∈ l, a.sameBinding b = true → aliasTargetsAgree a.target b.target = true := by
  constructor
  · intro h a ha b hb hab
    by_cases hne : a = b
    · rw [hne]; exact agree_refl _
    cases hd : aliasTargetsAgree a.target b.target
    · exfalso
      rcases pair_sublist_of_mem ha hb hne with hs | hs
      · exact conflictIn_ne_none_of_pair hT hs hab hd h
      · exact conflictIn_ne_none_of_pair hT hs (by rw [sameBinding_symm]; exact hab)
          (by rw [agree_symm]; exact hd) h
    · rfl
  · intro h
    cases hc : aliasDeclarationConflictIn? l with
    | none => rfl
    | some p =>
      obtain ⟨f, t⟩ := p
      obtain ⟨hne, a, ha, b, hb, hab, rfl, rfl⟩ := aliasDeclarationConflictIn_sound hc
      rw [h a ha b hb hab] at hne; cases hne

/-! ## 5. Traversal order: which pair is reported -/

/-- **THE FIRST CONFLICT IN TRAVERSAL ORDER.** On the transitivity domain: when the occurrences
    before `b` hold no disagreeing binding-sharing pair, `b` disagrees with `a`, and `a` is the first
    occurrence that shares `b`'s binding, the scan reports exactly `a`'s target and then `b`'s — the
    first written target of the binding and the first that disagrees with it. -/
theorem conflictIn_first_conflict (pre₁ pre₂ post : List AliasDeclarationOccurrence)
    (a b : AliasDeclarationOccurrence)
    (hT : BindingTransitive (pre₁ ++ a :: pre₂ ++ b :: post))
    (hclean : ∀ x ∈ pre₁ ++ a :: pre₂, ∀ y ∈ pre₁ ++ a :: pre₂,
      x.sameBinding y = true → aliasTargetsAgree x.target y.target = true)
    (hfirst : ∀ x ∈ pre₁, x.sameBinding b = false)
    (hab : a.sameBinding b = true) (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictIn? (pre₁ ++ a :: pre₂ ++ b :: post) = some (a.target, b.target) := by
  have hpre : scan [] (pre₁ ++ a :: pre₂) = none := by
    cases hc : scan [] (pre₁ ++ a :: pre₂) with
    | none => rfl
    | some p =>
      obtain ⟨f, t⟩ := p
      obtain ⟨hne, x, hx, y, hy, hxy, rfl, rfl⟩ := aliasDeclarationConflictGo_sound hc
      rw [List.nil_append] at hx
      rw [hclean x hx y hy hxy] at hne; cases hne
  unfold aliasDeclarationConflictIn?
  rw [go_append_of_none _ hpre]
  have hmem : ∀ x ∈ remembered [] (pre₁ ++ a :: pre₂), x ∈ pre₁ ++ a :: pre₂ ++ b :: post := by
    intro x hx
    rcases mem_of_mem_remembered hx with h | h
    · cases h
    · exact List.mem_append_left _ h
  have haR : a ∈ remembered [] (pre₁ ++ a :: pre₂) := by
    rw [remembered_append]
    simp only [remembered]
    have hnone : (remembered [] pre₁).find? (fun x => x.sameBinding a) = none :=
      List.find?_eq_none.2 (fun x hx => by
        rcases mem_of_mem_remembered hx with h | h
        · cases h
        · intro hxa
          have := hT x (by simp [h]) a (by simp) b (by simp) hxa hab
          rw [hfirst x h] at this; cases this)
    rw [hnone]
    exact mem_remembered_of_mem_seen _ List.mem_cons_self
  have hpw := remembered_pairwise (seen := []) (pre₁ ++ a :: pre₂) List.Pairwise.nil
  have hfind : (remembered [] (pre₁ ++ a :: pre₂)).find? (fun x => x.sameBinding b) = some a := by
    cases hf : (remembered [] (pre₁ ++ a :: pre₂)).find? (fun x => x.sameBinding b) with
    | none => exact absurd hab (by simpa using List.find?_eq_none.1 hf a haR)
    | some r =>
      have hr := List.mem_of_find?_eq_some hf
      have hrb : r.sameBinding b = true := by simpa using List.find?_some hf
      have hra : r.sameBinding a = true :=
        hT r (hmem r hr) b (by simp) a (by simp) hrb (by rw [sameBinding_symm]; exact hab)
      rw [eq_of_pairwise hpw hr haR hra]
  simp [aliasDeclarationConflictIn?.go, hfind, hdis]

/-! ## 6. Through the expression and the public run

The rule scans `aliasOccurrencesExpr e preludeAlg.asScopeCtx false`: each identified alias at the
scope its occurrence binds in, in INPUT TRAVERSAL ORDER — an alias's own occurrence first, then
its level's opens, properties, rows (an alias: its target) and host parent scope (the replaced
rule's C# scan used the same preorder). The public run applies it to the IDENTIFIED
tree (`AdmittedSet.identified`). -/

/-- The occurrences the alias declaration rule scans for an expression, in input traversal order. -/
abbrev occurrences (e : Expr) : List AliasDeclarationOccurrence :=
  aliasOccurrencesExpr e preludeAlg.asScopeCtx false

theorem conflictExpr_eq (e : Expr) :
    aliasDeclarationConflictExpr? e = aliasDeclarationConflictIn? (occurrences e) := rfl

/-- § 3 for an expression: a later occurrence in the declaring context of the first occurrence of
    its binding, with a disagreeing written target, is a conflict of the expression. -/
theorem conflictExpr_context (e : Expr) (pre mid post : List AliasDeclarationOccurrence)
    (a b : AliasDeclarationOccurrence) (h : occurrences e = pre ++ a :: mid ++ b :: post)
    (hfirst : ∀ x ∈ pre, x.sameBinding a = false) (hctx : OneContext a b)
    (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictExpr? e ≠ none := by
  rw [conflictExpr_eq, h]; exact conflictIn_context pre mid post a b hfirst hctx hdis

/-- In the traversal of an expression, consider a binding whose matching occurrences all have one
    parent. Any two disagreeing occurrences force a conflict, even if both follow an agreeing
    representative. Other bindings and their declaring chains are unrestricted. -/
theorem conflictExpr_context_pair (e : Expr) {a b : AliasDeclarationOccurrence}
    (ha : a ∈ occurrences e) (hb : b ∈ occurrences e) (hab : OneContext a b)
    (hlevel : ∀ x ∈ occurrences e, x.sameBinding a = true → x.parent = a.parent)
    (hdis : aliasTargetsAgree a.target b.target = false) : aliasDeclarationConflictExpr? e ≠ none := by
  intro clean
  cases hf : (occurrences e).find? (fun x => x.sameBinding a) with
  | none => exact (List.find?_eq_none.1 hf a ha) (sameBinding_refl a)
  | some first =>
    obtain ⟨hmatch, pre, tail, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.1 hf
    have hctx : OneContext first a := by
      refine ⟨?_, hlevel first (List.mem_of_find?_eq_some hf) hmatch⟩
      apply Classical.byContradiction
      intro hne
      rw [sameBinding_of_declaration_ne (a := first) (b := a) hne] at hmatch
      cases hmatch
    have firstAgrees (x : AliasDeclarationOccurrence) (hx : x ∈ occurrences e)
        (hfx : OneContext first x) : aliasTargetsAgree first.target x.target = true := by
      rw [hsplit, List.mem_append, List.mem_cons] at hx
      rcases hx with hp | rfl | ht
      · have hm : x.sameBinding a = true := by
          rw [← hctx.sameBinding_right, sameBinding_symm]
          exact hfx.sameBinding
        have hn := hbefore x hp
        simp [hm] at hn
      · exact agree_refl _
      · obtain ⟨mid, post, rfl⟩ := List.mem_iff_append.1 ht
        cases hd : aliasTargetsAgree first.target x.target with
        | true => rfl
        | false =>
          apply False.elim
          apply conflictExpr_context e pre mid post first x _ _ hfx hd clean
          · simpa only [List.append_assoc, List.cons_append] using hsplit
          · intro y hy
            rw [hctx.sameBinding_right]
            simpa using hbefore y hy
    have hfa := firstAgrees a ha hctx
    have hfb := firstAgrees b hb ⟨hctx.1.trans hab.1, hctx.2.trans hab.2⟩
    rw [agree_symm] at hfa
    have hagree := agree_trans hfa hfb
    rw [hdis] at hagree
    cases hagree

/-- § 4 for an expression: on the transitivity domain of its occurrences, an expression has no alias
    declaration conflict exactly when every binding-sharing pair of occurrences agrees. -/
theorem conflictExpr_none_iff (e : Expr) (hT : BindingTransitive (occurrences e)) :
    aliasDeclarationConflictExpr? e = none ↔
      ∀ a ∈ occurrences e, ∀ b ∈ occurrences e,
        a.sameBinding b = true → aliasTargetsAgree a.target b.target = true :=
  conflictIn_none_iff hT

/-- In one declaring level every occurrence of a callable declaration must agree with every
    other occurrence of it. The common parent supplies the transitivity and activation facts. -/
theorem conflictExpr_one_level_iff (e : Expr) (parent : Option ScopeCtx)
    (hlevel : ∀ a ∈ occurrences e, a.parent = parent) :
    aliasDeclarationConflictExpr? e = none ↔
      ∀ a ∈ occurrences e, ∀ b ∈ occurrences e,
        PropertyIdentity.callableDeclaration (some a.declaration) =
          PropertyIdentity.callableDeclaration (some b.declaration) →
        aliasTargetsAgree a.target b.target = true := by
  rw [conflictExpr_none_iff e (bindingTransitive_of_uniform_profile (parent.map idProfile)
    (fun a ha => congrArg (Option.map idProfile) (hlevel a ha)))]
  constructor
  · intro h a ha b hb hdecl
    exact h a ha b hb (OneContext.sameBinding ⟨hdecl, (hlevel a ha).trans (hlevel b hb).symm⟩)
  · intro h a ha b hb hab
    apply h a ha b hb
    apply Classical.byContradiction
    intro hne
    rw [sameBinding_of_declaration_ne (a := a) (b := b) hne] at hab
    cases hab

/-- § 5 for an expression: the reported pair is the first conflict in traversal order. -/
theorem conflictExpr_first_conflict (e : Expr) (pre₁ pre₂ post : List AliasDeclarationOccurrence)
    (a b : AliasDeclarationOccurrence) (h : occurrences e = pre₁ ++ a :: pre₂ ++ b :: post)
    (hT : BindingTransitive (occurrences e))
    (hclean : ∀ x ∈ pre₁ ++ a :: pre₂, ∀ y ∈ pre₁ ++ a :: pre₂,
      x.sameBinding y = true → aliasTargetsAgree x.target y.target = true)
    (hfirst : ∀ x ∈ pre₁, x.sameBinding b = false)
    (hab : a.sameBinding b = true) (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictExpr? e = some (a.target, b.target) := by
  rw [h] at hT
  rw [conflictExpr_eq, h]
  exact conflictIn_first_conflict pre₁ pre₂ post a b hT hclean hfirst hab hdis

/-- With a clean host-token scan, on the transitivity domain, the host provenance check passes exactly
    when every binding-sharing pair of occurrences agrees. -/
theorem hostProvenance_none_iff_agree (e : Expr)
    (hm : ((scanHostProvenanceExpr e).run {}).2.misplaced = false)
    (hc : ((scanHostProvenanceExpr e).run {}).2.conflict = none)
    (hT : BindingTransitive (occurrences e)) :
    hostProvenanceViolation? e = none ↔
      ∀ a ∈ occurrences e, ∀ b ∈ occurrences e,
        a.sameBinding b = true → aliasTargetsAgree a.target b.target = true := by
  rw [hostProvenanceViolation_none_iff, ← conflictExpr_none_iff e hT]
  simp [hm, hc]

/-- **THE PUBLIC RUN REFUSES A CONTEXT CONFLICT.** If the identified tree holds, after the first
    occurrence of a binding, an occurrence of its declaring context with a disagreeing written
    target, the public run fails with a validator error and returns its entry state, for every
    root-row input: nothing is evaluated or published. -/
theorem public_refused_context (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (pre mid post : List AliasDeclarationOccurrence) (a b : AliasDeclarationOccurrence)
    (h : occurrences (identified e) = pre ++ a :: mid ++ b :: post)
    (hfirst : ∀ x ∈ pre, x.sameBinding a = false) (hctx : OneContext a b)
    (hdis : aliasTargetsAgree a.target b.target = false) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_aliasDeclaration e rootRows s
    (conflictExpr_context _ pre mid post a b h hfirst hctx hdis)

/-- **THE PUBLIC REFUSAL NAMES THE FIRST CONFLICT.** For a received program with no activated host
    level (which the incoming check refuses first) and a clean host-token scan, on the transitivity
    domain, the public run refuses with the message that names the first written target of the
    binding and the first target in traversal order that disagrees with it. -/
theorem public_refused_first_conflict (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (pre₁ pre₂ post : List AliasDeclarationOccurrence) (a b : AliasDeclarationOccurrence)
    (incoming : e.holdsActivatedHostLevel = false)
    (hm : ((scanHostProvenanceExpr (identified e)).run {}).2.misplaced = false)
    (hc : ((scanHostProvenanceExpr (identified e)).run {}).2.conflict = none)
    (h : occurrences (identified e) = pre₁ ++ a :: pre₂ ++ b :: post)
    (hT : BindingTransitive (occurrences (identified e)))
    (hclean : ∀ x ∈ pre₁ ++ a :: pre₂, ∀ y ∈ pre₁ ++ a :: pre₂,
      x.sameBinding y = true → aliasTargetsAgree x.target y.target = true)
    (hfirst : ∀ x ∈ pre₁, x.sameBinding b = false)
    (hab : a.sameBinding b = true) (hdis : aliasTargetsAgree a.target b.target = false) :
    (viewAdmittingRunResultM e rootRows).runState s =
      (.error (.illegalInEval (aliasDeclarationConflictMessage
        (aliasDeclarationTargetName a.target) (aliasDeclarationTargetName b.target))), s) :=
  public_refused_aliasDeclaration_exact e rootRows s a.target b.target incoming hm hc
    (conflictExpr_first_conflict _ pre₁ pre₂ post a b h hT hclean hfirst hab hdis)

/-! ## 7. Controls: distinct levels and traversal order

The hypotheses of §§ 3–6 are necessary in the expected sense: occurrences that do not share a
binding never pair, whatever their targets, and the reported pair moves with traversal order.
All of these are kernel theorems. Where a control needs two disagreeing targets, disagreement is a
hypothesis. Section 9 checks concrete disagreements with the interpreter. -/

/-- Two occurrences under two IDENTIFIED declaring levels with different declaration identities
    never share a binding, whatever their declarations and targets. -/
theorem sameBinding_distinct_levels (d₁ d₂ : PropertyIdentity) (t₁ t₂ : Expr) (p q : Option ScopeCtx)
    (ps qs : List Ident) (o o' : List Expr) (pr pr' : List PropDef) (out out' : List Expr)
    (br br' : List CondBranch) (act act' : Option Nat) (x y : PropertyIdentity) (h : x ≠ y) :
    AliasDeclarationOccurrence.sameBinding ⟨d₁, some (.mk p ps o pr out br act (some x)), t₁⟩
      ⟨d₂, some (.mk q qs o' pr' out' br' act' (some y)), t₂⟩ = false := by
  have hxy : (x == y) = false := by simpa using h
  rw [sameBinding_eq]
  cases p <;> cases q <;> simp [viewRetainingSameParent, viewRetainingSameDeclaringScope, hxy]

/-- One declaring level in two ACTIVATIONS is two declaring contexts: its occurrences never share a
    binding, whatever their targets. -/
theorem sameBinding_distinct_activations (d : PropertyIdentity) (t₁ t₂ : Expr) (p : Option ScopeCtx)
    (ps : List Ident) (o : List Expr) (pr : List PropDef) (out : List Expr) (br : List CondBranch)
    (id : Option PropertyIdentity) (n m : Nat) (h : n ≠ m) :
    AliasDeclarationOccurrence.sameBinding ⟨d, some (.mk p ps o pr out br (some n) id), t₁⟩
      ⟨d, some (.mk p ps o pr out br (some m) id), t₂⟩ = false := by
  rw [sameBinding_eq]
  simp [compatibleActivations, h]

/-- Two occurrences that share no binding make no conflict, whatever their targets. -/
theorem conflictIn_pair_none_of_unrelated {a b : AliasDeclarationOccurrence}
    (h : a.sameBinding b = false) : aliasDeclarationConflictIn? [a, b] = none := by
  simp [aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go, h]

/-- Consistent reuse: two occurrences with agreeing written targets make no conflict, whatever their
    contexts. -/
theorem conflictIn_pair_none_of_agree {a b : AliasDeclarationOccurrence}
    (h : aliasTargetsAgree a.target b.target = true) : aliasDeclarationConflictIn? [a, b] = none := by
  cases hab : a.sameBinding b <;> simp [aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go, hab, h]

/-- The witness shape: two occurrences of one declaring context with disagreeing targets. -/
theorem conflictIn_pair_context {a b : AliasDeclarationOccurrence} (hctx : OneContext a b)
    (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictIn? [a, b] = some (a.target, b.target) :=
  conflictIn_context_exact [] [] [] a b (fun _ h => by cases h) hctx hdis
    (by simp [aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go])

/-- Traversal order within one context: the first disagreeing occurrence stops the scan. With three
    occurrences of one context whose first two disagree, the pair reported is the first two, whatever
    the third. -/
theorem order_first_pair_wins {a b c : AliasDeclarationOccurrence} (hab : OneContext a b)
    (hdis : aliasTargetsAgree a.target b.target = false) :
    aliasDeclarationConflictIn? [a, b, c] = some (a.target, b.target) :=
  conflictIn_context_exact [] [] [c] a b (fun _ h => by cases h) hab hdis
    (by simp [aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go])

/-- The reported first target is the binding's FIRST written target: with `a` and `b` agreeing and
    `c` disagreeing with `a`, the scan reports `a`'s target, not `b`'s, even when the two are
    different expressions (§ 8: `order_reports_first_block`). -/
theorem order_reports_first_written_target {a b c : AliasDeclarationOccurrence} (hab : OneContext a b)
    (hac : OneContext a c) (hagree : aliasTargetsAgree a.target b.target = true)
    (hdis : aliasTargetsAgree a.target c.target = false) :
    aliasDeclarationConflictIn? [a, b, c] = some (a.target, c.target) :=
  conflictIn_context_exact [] [b] [] a c (fun _ h => by cases h) hac hdis
    (by simp [aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go, hab.sameBinding, hagree])

/-- Traversal order between contexts: two contexts that share no binding, each with a conflict,
    interleaved as `a₁, a₂, b₂, b₁` — the conflict COMPLETED first in traversal order is reported. -/
theorem order_interleaved_contexts {a₁ b₁ a₂ b₂ : AliasDeclarationOccurrence}
    (h₂ : OneContext a₂ b₂) (hsep : a₁.sameBinding a₂ = false)
    (hdis₂ : aliasTargetsAgree a₂.target b₂.target = false) :
    aliasDeclarationConflictIn? [a₁, a₂, b₂, b₁] = some (a₂.target, b₂.target) :=
  conflictIn_context_exact [a₁] [] [b₁] a₂ b₂ (fun x hx => by simp at hx; rw [hx]; exact hsep) h₂ hdis₂
    (by simp [aliasDeclarationConflictIn?, aliasDeclarationConflictIn?.go, hsep])

/-! ## 8. The written target view

`aliasTargetsAgree` compares PRINTED written target views. The kernel can compute a view but not
print one, so the kernel proves AGREEMENT from equal views (`agree_of_view_eq`) and never
disagreement. Each constructor's view is its own constructor over its children's views, except
that an algorithm written in a target is replaced by its callable declaration alone and a leaf is
itself. C# `WrittenDeclarations.SameWritten` (the replaced rule's comparison, moved) makes the same
structural comparison directly: spans and front-end metadata take no part (a Lean expression has
none), a block is its declaration object (a builtin its id). Since the owner decision of 2026-12-11
it also compares the scope a block is pre-wired under, as the one declaration rule's
`writtenExprsAgree` does over this view; the former rule stated here never did. -/

/-- A block written in a target is its callable declaration: body, kind, parent wiring and owned
    view take no part. -/
theorem writtenTargetView_block (a : Algorithm) (h : ∀ x, a ≠ .builtin x) :
    (Expr.algorithmExpr a).writtenTargetView =
      .algorithmExpr (.mk none [] [] [] [] (PropertyIdentity.callableDeclaration a.declarationId)) := by
  cases a with
  | builtin x => exact absurd rfl (h x)
  | _ => simp [Expr.writtenTargetView, Expr.writtenTargetViewUsing]

/-- A builtin written in a target is itself (C#: its `BuiltinId`). -/
theorem writtenTargetView_builtin (x : Builtin) :
    (Expr.algorithmExpr (.builtin x)).writtenTargetView = .algorithmExpr (.builtin x) := by
  simp [Expr.writtenTargetView, Expr.writtenTargetViewUsing]

/-- Leaves are their own views: names (`resolve` and `param` stay distinct constructors), literals
    and empty sequences (with their depth). -/
theorem writtenTargetView_leaves (n : Ident) (i : Int) (s : String) (v : Bool) (d : Nat) :
    (Expr.resolve n).writtenTargetView = .resolve n ∧ (Expr.param n).writtenTargetView = .param n ∧
      (Expr.num i).writtenTargetView = .num i ∧ (Expr.stringLiteral s).writtenTargetView = .stringLiteral s ∧
      (Expr.boolLiteral v).writtenTargetView = .boolLiteral v ∧
      (Expr.emptySequence d).writtenTargetView = .emptySequence d := by
  simp [Expr.writtenTargetView, Expr.writtenTargetViewUsing]

/-- Two blocks of one callable declaration are one written target, whatever their bodies, kinds,
    parents or owned views (C#: `ReferenceEquals` of the declarations). -/
theorem agree_blocks_of_declaration (a b : Algorithm) (ha : ∀ x, a ≠ .builtin x) (hb : ∀ x, b ≠ .builtin x)
    (h : PropertyIdentity.callableDeclaration a.declarationId =
      PropertyIdentity.callableDeclaration b.declarationId) :
    aliasTargetsAgree (.algorithmExpr a) (.algorithmExpr b) = true :=
  agree_of_view_eq (by rw [writtenTargetView_block a ha, writtenTargetView_block b hb, h])

/-- Two owned views of one shared declaration: one written target. -/
theorem agree_shared_views (a b : Algorithm) (ha : ∀ x, a ≠ .builtin x) (hb : ∀ x, b ≠ .builtin x)
    (d v w : Nat) :
    aliasTargetsAgree (.algorithmExpr (a.withDeclarationId (some (.sharedView d v))))
      (.algorithmExpr (b.withDeclarationId (some (.sharedView d w)))) = true := by
  apply agree_blocks_of_declaration
  · intro x; cases a <;> simp [Algorithm.withDeclarationId] <;> exact absurd rfl (ha _)
  · intro x; cases b <;> simp [Algorithm.withDeclarationId] <;> exact absurd rfl (hb _)
  · cases a <;> cases b <;> simp_all [Algorithm.withDeclarationId, Algorithm.declarationId,
      PropertyIdentity.callableDeclaration]

/-- The views are compositional: equal views of the children give equal views of the parent (shown
    for the dot edge, whose fallback and argument bundle both take part). -/
theorem writtenTargetView_dotMember (t f : Expr) (name : Ident) (args? : Option (List Expr)) :
    (Expr.dotMember t name f args?).writtenTargetView =
      .dotMember t.writtenTargetView name f.writtenTargetView (args?.map (·.map Expr.writtenTargetView)) := by
  cases args? <;> simp [Expr.writtenTargetView, Expr.writtenTargetViewUsing]

/-- The block control of `order_reports_first_written_target`: two occurrences of one context whose
    targets are two different blocks of ONE declaration agree, so with a disagreeing third target the
    scan reports the first block, not the second. -/
theorem order_reports_first_block (d : PropertyIdentity) (parent : Option ScopeCtx) (k : PropertyIdentity)
    (body₁ body₂ : List Expr) (third : Expr)
    (hdis : aliasTargetsAgree (.algorithmExpr (.mk none [] [] [] body₁ (some k))) third = false) :
    aliasDeclarationConflictIn?
        [⟨d, parent, .algorithmExpr (.mk none [] [] [] body₁ (some k))⟩,
         ⟨d, parent, .algorithmExpr (.mk none [] [] [] body₂ (some k))⟩, ⟨d, parent, third⟩] =
      some (.algorithmExpr (.mk none [] [] [] body₁ (some k)), third) :=
  order_reports_first_written_target ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (agree_blocks_of_declaration _ _ (fun _ h => by cases h) (fun _ h => by cases h) rfl) hdis

/-! ## 9. Interpreter checks (`#guard`)

The concrete fixtures below are interpreter checks (`#guard` evaluates `reprStr`). The
`bindingTransitive_of_B` and `pairsAgree_of_B` implications are kernel theorems. The checks show, per supported constructor,
a pair of targets that differ in exactly that constructor's own field (the C# twin is
`WrittenDeclarations.SameWritten`, pinned in `AliasDeclarationConflictAdmissionTests`
and, end to end through the encoder, by HP-36), the traversal order through real expressions,
the distinct-level controls through real expressions, and that the fixtures' occurrence lists lie
in the transitivity domain, where the scan's verdict is § 4's characterization. -/

/-- `BindingTransitive`, decided. -/
def bindingTransitiveB (l : List AliasDeclarationOccurrence) : Bool :=
  l.all fun x => l.all fun y => l.all fun z => !(x.sameBinding y && y.sameBinding z) || x.sameBinding z

theorem bindingTransitive_of_B {l : List AliasDeclarationOccurrence} (h : bindingTransitiveB l = true) :
    BindingTransitive l := by
  intro x hx y hy z hz hxy hyz
  simp only [bindingTransitiveB, List.all_eq_true] at h
  simpa [hxy, hyz] using h x hx y hy z hz

/-- Every binding-sharing pair agrees (the right side of `conflictIn_none_iff`), decided. -/
def pairsAgreeB (l : List AliasDeclarationOccurrence) : Bool :=
  l.all fun a => l.all fun b => !a.sameBinding b || aliasTargetsAgree a.target b.target

theorem pairsAgree_of_B {l : List AliasDeclarationOccurrence} (h : pairsAgreeB l = true) :
    ∀ a ∈ l, ∀ b ∈ l, a.sameBinding b = true → aliasTargetsAgree a.target b.target = true := by
  intro a ha b hb hab
  simp only [pairsAgreeB, List.all_eq_true] at h
  simpa [hab] using h a ha b hb

/-- On the domain, the scan's verdict is the characterization; for `#guard`. -/
def characterizedB (e : Expr) : Bool :=
  let l := occurrences (identified e)
  bindingTransitiveB l && ((aliasDeclarationConflictExpr? (identified e)).isNone == pairsAgreeB l)

/-- The violation the rule reports for the identified tree, by target names. -/
def reported (e : Expr) : Option AdmissionViolation := aliasDeclarationViolation? (identified e)

/-! ### Per constructor: one field differs, the targets disagree; the view erases block bodies -/

-- Leaves: names (resolve vs param), literal values and kinds, empty-sequence depth.
#guard aliasTargetsAgree (resolve "C") (resolve "D") == false
#guard aliasTargetsAgree (resolve "C") (.param "C") == false
#guard aliasTargetsAgree (num 1) (num 2) == false
#guard aliasTargetsAgree (num 1) (.stringLiteral "1") == false
#guard aliasTargetsAgree (.stringLiteral "a") (.stringLiteral "b") == false
#guard aliasTargetsAgree (.boolLiteral true) (.boolLiteral false) == false
#guard aliasTargetsAgree (.emptySequence 0) (.emptySequence 1) == false
-- Operators: the operator and every operand.
#guard aliasTargetsAgree (.unary .minus (num 1)) (.unary .not (num 1)) == false
#guard aliasTargetsAgree (.unary .minus (num 1)) (.unary .minus (num 2)) == false
#guard aliasTargetsAgree (.binary .add (num 1) (num 2)) (.binary .sub (num 1) (num 2)) == false
#guard aliasTargetsAgree (.binary .add (num 1) (num 2)) (.binary .add (num 1) (num 3)) == false
#guard aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.le, num 2⟩]) == false
#guard aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.lt, num 3⟩]) == false
#guard aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.lt, num 2⟩, ⟨.lt, num 3⟩]) == false
-- Selection, joins, spreads, lists, captures and calls: every child and the list lengths.
#guard aliasTargetsAgree (.index (resolve "X") [num 0]) (.index (resolve "X") [num 1]) == false
#guard aliasTargetsAgree (.index (resolve "X") [num 0]) (.index (resolve "X") [num 0, num 1]) == false
#guard aliasTargetsAgree (.sequenceConstruct (num 1) (num 2)) (.sequenceConstruct (num 2) (num 1)) == false
#guard aliasTargetsAgree (.sequenceSpread (resolve "X")) (resolve "X") == false
#guard aliasTargetsAgree (.listLiteral [num 1, num 2]) (.capture [num 1, num 2]) == false
#guard aliasTargetsAgree (.listLiteral [num 1, num 2]) (.listLiteral [num 2, num 1]) == false
#guard aliasTargetsAgree (.call (resolve "F") [num 1]) (.call (resolve "F") [num 2]) == false
#guard aliasTargetsAgree (.call (resolve "F") [num 1]) (.call (resolve "G") [num 1]) == false
-- The dot edge: target, member name, EFFECTIVE fallback and argument bundle (`none` vs `some []`),
-- the C# `SameWrittenTarget_IsStructuralAndPositionBlind` rows.
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (Expr.dotCall (resolve "R") "n" none) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (Expr.dotCall (resolve "S") "m" none) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (.dotMember (resolve "R") "m" (.param "m") none) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (Expr.dotCall (resolve "R") "m" (some [])) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (resolve "C") == false
-- An explicit default fallback IS the smart constructor's (C#: `EffectiveLexicalFallback`).
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (.dotMember (resolve "R") "m" (resolve "m") none)
-- Blocks: one declaration agrees whatever the bodies, kinds and owned views; two declarations
-- disagree even with equal bodies; a builtin is its tag (C#: `BlocksInTargets_AreComparedByDeclaration`).
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11))))
  (.algorithmExpr ((alg [] [] [] [num 2]).withDeclarationId (some (.shared 11))))
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11))))
  (.algorithmExpr (Algorithm.alias none [] [] (resolve "Q") (some (.sharedView 11 3))))
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11))))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 12)))) == false
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.syntax 11))))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11)))) == false
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (.builtin .tickBuiltin))
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (.builtin .countBuiltin)) == false
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11)))) == false
-- The internal C# fixture SameWrittenTarget_ModuleMarkOnACopy exposes this encoding boundary:
-- its two block objects share a declaration, but the encoder writes different identity tags.
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.module 11))))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11)))) == false
-- Raw, unidentified Lean blocks both project to the absent declaration. Public runs identify
-- the tree first. HP-36h checks separately constructed, equal-bodied C# blocks on that route.
#guard aliasTargetsAgree (.algorithmExpr (alg [] [] [] [num 1])) (.algorithmExpr (alg [] [] [] [num 2]))

/-! ### Through real expressions: traversal order and distinct levels -/

/-- An alias of declaration `shared d` to the name `target`. -/
def aliasTo (d : Nat) (target : Ident) : Algorithm := .alias none [] [] (resolve target) (some (.shared d))

/-- A block of declaration `shared d` with the rows `rows`. -/
def blockWith (d : Nat) (rows : List Expr) : Expr :=
  .algorithmExpr ((alg [] [] [] rows).withDeclarationId (some (.shared d)))

/-- A level with an open-head pair, a property pair and a row pair, each one declaration with two
    targets; and optionally a host-built parent scope with a pair of its own. -/
def ordered (opens props rows host : Bool) : Expr :=
  .algorithmExpr (.mk
    (if host then some (.mk none [] [] [privateProp "H1" (aliasTo 4 "H1"), privateProp "H2" (aliasTo 4 "H2")]
      [] [] none (some (.host 9))) else none)
    [] (if opens then [.algorithmExpr (aliasTo 1 "O1"), .algorithmExpr (aliasTo 1 "O2")] else [])
    (if props then [privateProp "P1" (aliasTo 2 "P1"), privateProp "P2" (aliasTo 2 "P2")] else [])
    ((if rows then [.algorithmExpr (aliasTo 3 "R1"), .algorithmExpr (aliasTo 3 "R2")] else []) ++ [num 0]))

-- Opens before properties before rows before the host parent scope (C# `Scan`, the same preorder).
#guard reported (ordered true true true true) == some (.aliasDeclarationConflict "O1" "O2")
#guard reported (ordered false true true true) == some (.aliasDeclarationConflict "P1" "P2")
#guard reported (ordered false false true true) == some (.aliasDeclarationConflict "R1" "R2")
#guard reported (ordered false false false true) == some (.aliasDeclarationConflict "H1" "H2")
#guard reported (ordered false false false false) == none
-- An alias's own occurrence, then its target's contents, then the next row: a conflict inside the
-- first alias's target block precedes the alias pair's own conflict, and follows it when the pair's
-- other alias comes first.
#guard reported (.listLiteral [.algorithmExpr (.alias none [] [] (blockWith 60 [.algorithmExpr (aliasTo 6 "T1"),
      .algorithmExpr (aliasTo 6 "T2"), num 0]) (some (.shared 5))),
    .algorithmExpr (.alias none [] [] (resolve "Z") (some (.shared 5)))]) ==
  some (.aliasDeclarationConflict "T1" "T2")
#guard reported (.listLiteral [.algorithmExpr (.alias none [] [] (resolve "Z") (some (.shared 5))),
    .algorithmExpr (.alias none [] [] (blockWith 60 [.algorithmExpr (aliasTo 6 "T1"),
      .algorithmExpr (aliasTo 6 "T2"), num 0]) (some (.shared 5)))]) ==
  some (.aliasDeclarationConflict "Z" "(algorithmExpr)")
-- Blocks compare by declaration: two alias targets that are one block declaration agree, so the
-- pair is consistent, and the two copies' own aliases are then ONE declaring context and conflict.
#guard reported (.listLiteral [.algorithmExpr (.alias none [] [] (.algorithmExpr (aliasTo 6 "T1")) (some (.shared 5))),
    .algorithmExpr (.alias none [] [] (.algorithmExpr (aliasTo 6 "T2")) (some (.shared 5)))]) ==
  some (.aliasDeclarationConflict "T1" "T2")
-- The first written target of the binding is reported, not a later agreeing one.
#guard reported (.algorithmExpr (alg [] [] [privateProp "A" (aliasTo 7 "F"), privateProp "B" (aliasTo 7 "F"),
    privateProp "C" (aliasTo 7 "G"), privateProp "D" (aliasTo 7 "H")] [num 0])) ==
  some (.aliasDeclarationConflict "F" "G")

-- Distinct levels: one declaration in a level and in its nested level, in two sibling owners of two
-- declarations, and under two host levels — no pair, whatever the targets.
#guard reported (.algorithmExpr (alg [] [] [privateProp "A" (aliasTo 8 "F"),
    privateProp "L" (alg [] [] [privateProp "A" (aliasTo 8 "G")] [num 0])] [num 0])) == none
#guard reported (.listLiteral [.algorithmExpr ((alg [] [] [] [.algorithmExpr (aliasTo 8 "F")]).withDeclarationId (some (.shared 81))),
    .algorithmExpr ((alg [] [] [] [.algorithmExpr (aliasTo 8 "G")]).withDeclarationId (some (.shared 82)))]) == none
#guard reported (.algorithmExpr (alg [] [.algorithmExpr ((aliasTo 8 "F").withParent (some (.mk none [] [] [] [] [] none (some (.host 1))))),
    .algorithmExpr ((aliasTo 8 "G").withParent (some (.mk none [] [] [] [] [] none (some (.host 2)))))] [] [num 0])) == none
-- The same owner declaration reached twice IS one context.
#guard reported (.listLiteral [.algorithmExpr ((alg [] [] [] [.algorithmExpr (aliasTo 8 "F")]).withDeclarationId (some (.shared 81))),
    .algorithmExpr ((alg [] [] [] [.algorithmExpr (aliasTo 8 "G")]).withDeclarationId (some (.shared 81)))]) ==
  some (.aliasDeclarationConflict "F" "G")
-- Distinct activations (before identification, which clears activations): two contexts.
#guard (aliasDeclarationViolation? (.listLiteral [
    .algorithmExpr (alg [] [.algorithmExpr ((aliasTo 8 "F").withParent (some (.mk none [] [] [] [] [] (some 1) (some (.shared 40)))))] [] [num 0]),
    .algorithmExpr (alg [] [.algorithmExpr ((aliasTo 8 "G").withParent (some (.mk none [] [] [] [] [] (some 2) (some (.shared 40)))))] [] [num 0])])).isNone
-- Aliases without a declaration identity contribute no occurrence before identification, and
-- identification gives each its own.
#guard occurrences (.listLiteral [.algorithmExpr (.alias none [] [] (resolve "F")),
  .algorithmExpr (.alias none [] [] (resolve "G"))]) |>.isEmpty
#guard reported (.listLiteral [.algorithmExpr (.alias none [] [] (resolve "F")),
  .algorithmExpr (.alias none [] [] (resolve "G"))]) == none

/-! ### The fixtures lie in the transitivity domain, where the verdict is the characterization -/

#guard characterizedB (ordered true true true true)
#guard characterizedB (ordered false false false true)
#guard characterizedB (ordered false false false false)
#guard characterizedB (.algorithmExpr (alg [] [] [privateProp "A" (aliasTo 7 "F"), privateProp "B" (aliasTo 7 "F"),
    privateProp "C" (aliasTo 7 "G")] [num 0]))
#guard characterizedB (.algorithmExpr (alg [] [] [privateProp "A" (aliasTo 8 "F"),
    privateProp "L" (alg [] [] [privateProp "A" (aliasTo 8 "G")] [num 0])] [num 0]))
-- The host level without an identity and the identified levels have different profiles. The C#
-- encoder gives host levels tokens. This Lean fixture checks transitivity on the actual matches.
#guard characterizedB (.algorithmExpr (alg [] [.algorithmExpr ((aliasTo 8 "F").withParent (some (.mk none [] [] [] [] [] none none))),
    .algorithmExpr ((aliasTo 8 "G").withParent (some (.mk none [] [] [] [] [] none none)))]
  [privateProp "A" (aliasTo 8 "H")] [num 0]))

end KatLang.AliasDeclarationConverse
