import KatLangArityLaws.BinderCorrespondence
import KatLangArityLaws.NeedControl

open KatLang KatLang.BinderTrace

/-!
# Repeated-name group laws (NEED-04, Option C, owner decision of 2026-12-16)

R3 proved the production binder's per-occurrence repeated-name order and verdict
(`KatLangArityLaws/BinderTrace.lean`: `repeated_name_binding`, `traced_repeated_failure_points`,
`repeated_events_are_a_prefix_of_the_canonical_order`). Under Option C (superseding ALIAS-UNIFY-1's
group-aware rule, FU2's VALUE-first rule and S5's `retain` fold) each occurrence of a repeated
name projects its CALLABLE first, and the group's FIRST occurrence chooses the comparison: a
callable-bearing first occurrence makes the group a REFERENCE group, compared by identity alone
with no VALUE demand; a value-only first occurrence makes it a VALUE group, compared by whole
counted VALUE. An occurrence of the opposite kind is refused as a mixture right after its
projection. This module proves the group's DECLARATIVE laws on an explicit domain and connects
them to that same production traversal.

THE DOMAIN. A REPEATED NAME's contributions are a nonempty finite list of STABLE COMPLETED
observations (`Contribution`): the address the binder would bind, the contribution's complete
counted VALUE (`CountedResult`, value AND emitted count) and its independently available
CALLABLE identity (`Option Algorithm`). The laws are about such observations, not about
arbitrary expressions: moving a stateful or failing expression changes the work performed and
which failure is reached, and NO law here says that.

THE EQUALITY LAWS THE PROOFS USE, and where they come from:

* counted-value equality `==` on `CountedResult` is `=` — `Result.beq` is structural and total,
  and `LawfulBEq Result` is proved below, so the count is part of every comparison
  (`counted_beq_iff`);
* callable identity `sameRepeatedCallableIdentity` is REFLEXIVE and SYMMETRIC for every
  algorithm (`same_identity_refl`, `same_identity_symm`) and TRANSITIVE on the stated domain of
  equal `parentProfile` (`same_identity_trans`). Outside that domain the anonymous-declaration
  fallback compares opaque `reprStr` strings, and transitivity across a MIXED profile is NOT
  proved here — the premise is explicit wherever it is used (`CallableTransOn`).
  `CallableIdentityDomain.lean` proves transitivity whenever no compared level is decided by such
  a mixed fallback.

RESULTS (for `gfold`, the agreement fold, proved to be the production traversal):

1. STABLE-DOMAIN CORRECTNESS: success ⇔ `GroupCompatible`, the HOMOGENEOUS criterion — every
   contribution carries the same callable identity (`ReferenceGroup`), or every contribution is
   value-only with an equal counted VALUE (`ValueGroup`) (`gfold_ok_iff_compatible`). A mixture
   never succeeds, for every identity whatever its domain, in either order and at any number of
   occurrences (`gfold_ok_homogeneous`, `gfold_mixture_is_refused`), even when the callable would
   compute the other contribution's VALUE; two references to one callable agree whatever their
   VALUEs are (`gfold_same_identity_ignores_value`);
2. STABLE SATISFIABILITY PERMUTATION: acceptance is permutation invariant
   (`gfold_satisfiable_perm`) — never the schedule, the effects, which failure is first or its
   category;
3. THE ORIGINAL REPRESENTATIVE: the FIRST contribution — ONE supplied contribution, never a
   synthesized pairing (`gfold_rep_first`, `gfold_rep_mem`);
4. CONDITIONAL VALUE PRESERVATION: a VALUE group binds the same counted VALUE in every successful
   order (`gfold_perm_preserves_value_of_value_group`, with no identity premise); a reference
   group needs the explicit `Coherent` premise (`gfold_perm_preserves_value_of_coherent`);
   identity and availability are preserved in every case (`gfold_perm_preserves_identity`);
5. THE PRODUCTION BRIDGE: over a flat level of name patterns with stable capabilities, the
   production binder returns exactly the pure `flatBind`, and each repeated name's binding is its
   own `gfold` over its own occurrences in written order (`production_flat_head_is_flatBind`,
   `production_flat_binding_is_gfold`, `production_flat_binding_succeeds_iff_compatible`).

WHAT AN OCCURRENCE DEMANDS is an event law and lives with the schedule
(`BinderTrace.callable_occurrence_demands_nothing`,
`BinderTrace.value_occurrence_of_a_callable_group_demands_nothing`,
`BinderTrace.value_occurrence_demands_its_own_value`; `BinderGuards`, the `groupChannels`
witnesses). NESTED and mixed heads, with fresh-cell provenance, are `NestedRepeatedNames.lean`.
Repeated collecting names and repeated META binders are invalid signatures. Lean numbers are
`Int`: "the original representative" is results 3 and 5 (an original contribution by address);
Decimal128 representation is C# evidence (`NumericRepresentativeSelectionTests`,
`GroupAwareRepeatedNameTests`).
-/

namespace KatLang.RepeatedNameLaws

/-! ## Counted-value equality is equality -/

mutual
  theorem result_beq_refl : ∀ r : Result, Result.beq r r = true
    | .atom _ => by simp [Result.beq]
    | .str _ => by simp [Result.beq]
    | .bool _ => by simp [Result.beq]
    | .sequenceValue xs => by simp only [Result.beq]; exact result_beqList_refl xs
    | .listValue xs => by simp only [Result.beq]; exact result_beqList_refl xs
    | .callRef _ => by simp [Result.beq]
    | .argView _ => by simp [Result.beq]
    | .deferred _ => by simp [Result.beq]
    | .pendingList _ => by simp [Result.beq]

  theorem result_beqList_refl : ∀ xs : List Result, Result.beqList xs xs = true
    | [] => by simp [Result.beqList]
    | x :: xs => by
        simp only [Result.beqList, result_beq_refl x, result_beqList_refl xs, Bool.and_self]
end

mutual
  theorem result_eq_of_beq : ∀ a b : Result, Result.beq a b = true → a = b
    | .atom x, b, h => by cases b <;> simp_all [Result.beq]
    | .str x, b, h => by cases b <;> simp_all [Result.beq]
    | .bool x, b, h => by cases b <;> simp_all [Result.beq]
    | .callRef x, b, h => by cases b <;> simp_all [Result.beq]
    | .argView x, b, h => by cases b <;> simp_all [Result.beq]
    | .deferred x, b, h => by cases b <;> simp_all [Result.beq]
    | .pendingList x, b, h => by cases b <;> simp_all [Result.beq]
    | .sequenceValue xs, b, h => by
        cases b with
        | sequenceValue ys =>
            rw [result_eqList_of_beq xs ys (by simpa only [Result.beq] using h)]
        | _ => simp [Result.beq] at h
    | .listValue xs, b, h => by
        cases b with
        | listValue ys =>
            rw [result_eqList_of_beq xs ys (by simpa only [Result.beq] using h)]
        | _ => simp [Result.beq] at h

  theorem result_eqList_of_beq : ∀ a b : List Result, Result.beqList a b = true → a = b
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [Result.beqList] at h
    | _ :: _, [], h => by simp [Result.beqList] at h
    | x :: xs, y :: ys, h => by
        simp only [Result.beqList, Bool.and_eq_true] at h
        rw [result_eq_of_beq x y h.1, result_eqList_of_beq xs ys h.2]
end

instance : LawfulBEq Result where
  eq_of_beq {a b} h := result_eq_of_beq a b h
  rfl {a} := result_beq_refl a

/-- THE COUNTED COMPARISON IS EQUALITY, value and emitted count together: two counted results
    compare equal under the binder's `==` exactly when they are equal. -/
theorem counted_beq_iff (a b : CountedResult) : (a == b) = true ↔ a = b := beq_iff_eq

/-- Equal displayed values with different emitted counts are UNEQUAL contributions. -/
theorem counted_beq_needs_equal_counts (v : Result) (m n : Nat) (h : m ≠ n) :
    ((v, m) == (v, n)) = false := by
  simp [h]

/-! ## Callable identity: the total helpers and their laws -/

/-- The former `partial` body of `sameDeclaringScope`, accessor for accessor, is the defining
    equation of the total definition: the function is unchanged (the recursion is structural
    over a finite chain, so this equation determines it). -/
theorem same_declaring_scope_equation (left right : ScopeCtx) :
    sameDeclaringScope left right =
      match left.declarationId, right.declarationId with
      | some a, some b => a == b && left.params == right.params &&
          match left.parent, right.parent with
          | none, none => true
          | some p, some q => sameDeclaringScope p q
          | _, _ => false
      | _, _ => reprStr left.declaration == reprStr right.declaration := by
  cases left with
  | mk lp lps _ _ _ _ _ lid =>
    cases right with
    | mk rp rps _ _ _ _ _ rid =>
      cases lid <;> cases rid <;> cases lp <;> cases rp <;>
        simp [sameDeclaringScope, ScopeCtx.declarationId, ScopeCtx.params, ScopeCtx.parent]

/-- The former `partial` body of `compatibleActivations` is the total definition's equation. -/
theorem compatible_activations_equation (required actual : Option ScopeCtx) :
    compatibleActivations required actual =
      match required, actual with
      | none, none => true
      | some r, some a =>
          (r.activation.isNone || r.activation == a.activation) &&
            compatibleActivations r.parent a.parent
      | _, _ => false := by
  cases required with
  | none => cases actual <;> simp [compatibleActivations]
  | some r =>
    cases actual with
    | none => simp [compatibleActivations]
    | some a =>
      cases r; cases a
      simp [compatibleActivations, ScopeCtx.activation, ScopeCtx.parent]

/-! ### The identity components are lawful -/

theorem property_identity_eq_of_beq : ∀ a b : PropertyIdentity, (a == b) = true → a = b := by
  intro a b h; cases a <;> cases b <;> simp_all [BEq.beq, instBEqPropertyIdentity.beq]

theorem property_identity_beq_refl : ∀ a : PropertyIdentity, (a == a) = true := by
  intro a; cases a <;> simp [BEq.beq, instBEqPropertyIdentity.beq]

instance : LawfulBEq PropertyIdentity where
  eq_of_beq {a b} h := property_identity_eq_of_beq a b h
  rfl {a} := property_identity_beq_refl a

theorem builtin_eq_of_beq : ∀ a b : Builtin, (a == b) = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem builtin_beq_refl : ∀ a : Builtin, (a == a) = true := by
  intro a; cases a <;> decide

instance : LawfulBEq Builtin where
  eq_of_beq {a b} h := builtin_eq_of_beq a b h
  rfl {a} := builtin_beq_refl a

theorem beq_comm_of_lawful {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  cases h : (a == b) <;> cases h' : (b == a) <;> simp_all

/-! ### `sameDeclaringScope`: reflexive, symmetric, transitive on equal id profiles -/

theorem same_declaring_scope_refl : ∀ s : ScopeCtx, sameDeclaringScope s s = true
  | .mk p _ _ _ _ _ _ (some _) => by
      cases p with
      | none => simp [sameDeclaringScope]
      | some q => simp [sameDeclaringScope, same_declaring_scope_refl q]
  | .mk p _ _ _ _ _ _ none => by cases p <;> simp [sameDeclaringScope]

theorem same_declaring_scope_symm : ∀ l r : ScopeCtx, sameDeclaringScope l r = sameDeclaringScope r l
  | .mk lp lps _ _ _ _ _ (some a), .mk rp rps _ _ _ _ _ (some b) => by
      rcases lp with _ | p <;> rcases rp with _ | q
      · simp only [sameDeclaringScope]; rw [beq_comm_of_lawful a b, beq_comm_of_lawful lps rps]
      · simp [sameDeclaringScope]
      · simp [sameDeclaringScope]
      · simp only [sameDeclaringScope]
        rw [beq_comm_of_lawful a b, beq_comm_of_lawful lps rps, same_declaring_scope_symm p q]
  | .mk lp _ _ _ _ _ _ none, .mk rp _ _ _ _ _ _ rid => by
      rcases lp with _ | p <;> rcases rp with _ | q <;> rcases rid with _ | b <;>
        simp only [sameDeclaringScope] <;> exact beq_comm_of_lawful _ _
  | .mk lp _ _ _ _ _ _ (some a), .mk rp _ _ _ _ _ _ none => by
      rcases lp with _ | p <;> rcases rp with _ | q <;>
        simp only [sameDeclaringScope] <;> exact beq_comm_of_lawful _ _

/-- The DECLARATION-ID PRESENCE PROFILE of a scope chain: whether each level, innermost first,
    carries a declaration identity. `sameDeclaringScope` compares two levels structurally when
    both carry one and falls back to comparing printed declarations otherwise. -/
def idProfile : ScopeCtx → List Bool
  | .mk none _ _ _ _ _ _ id => [id.isSome]
  | .mk (some p) _ _ _ _ _ _ id => id.isSome :: idProfile p

/-- TRANSITIVITY of declaring-scope sameness on chains with the SAME id-presence profile. On
    such chains every compared level is either identified in all three (a structural
    comparison) or anonymous in all three (equality of printed declarations). A MIXED profile
    is not covered: there the fallback compares opaque `reprStr` strings of differently shaped
    levels, and no kernel fact relates them. -/
theorem same_declaring_scope_trans : ∀ x y z : ScopeCtx,
    idProfile x = idProfile y → idProfile y = idProfile z →
    sameDeclaringScope x y = true → sameDeclaringScope y z = true → sameDeclaringScope x z = true
  | .mk xp xps _ _ _ _ _ xid, .mk yp yps _ _ _ _ _ yid, .mk zp zps _ _ _ _ _ zid => by
      intro hxy hyz h1 h2
      rcases xid with _ | a <;> rcases yid with _ | b <;> rcases zid with _ | c <;>
        rcases xp with _ | p <;> rcases yp with _ | q <;> rcases zp with _ | r <;>
        simp only [idProfile, List.cons.injEq, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
          List.nil_eq, and_true] at hxy hyz <;>
        simp only [sameDeclaringScope, Bool.and_eq_true, beq_iff_eq, and_true,
          Bool.false_eq_true, and_false] at h1 h2 ⊢
      all_goals first
        | exact h1.trans h2
        | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        | exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩,
            same_declaring_scope_trans p q r hxy hyz h1.2 h2.2⟩

/-! ### `compatibleActivations` in both directions is equality of activation chains -/

/-- The activation of each level of a chain, innermost first. -/
def activationChain : Option ScopeCtx → List (Option Nat)
  | none => []
  | some (.mk p _ _ _ _ _ activation _) => activation :: activationChain p

theorem compatible_activations_both_iff : ∀ r a : Option ScopeCtx,
    (compatibleActivations r a = true ∧ compatibleActivations a r = true) ↔
      activationChain r = activationChain a
  | none, none => by simp [compatibleActivations, activationChain]
  | none, some (.mk _ _ _ _ _ _ _ _) => by simp [compatibleActivations, activationChain]
  | some (.mk _ _ _ _ _ _ _ _), none => by simp [compatibleActivations, activationChain]
  | some (.mk rp _ _ _ _ _ ra _), some (.mk ap _ _ _ _ _ aa _) => by
      have ih := compatible_activations_both_iff rp ap
      simp only [compatibleActivations, activationChain, Bool.and_eq_true, List.cons.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨?_, ih.mp ⟨h2, h4⟩⟩
        cases ra <;> cases aa <;> simp_all
      · rintro ⟨rfl, h⟩
        have := ih.mpr h
        cases ra <;> simp_all

theorem compatible_activations_refl (s : Option ScopeCtx) : compatibleActivations s s = true :=
  ((compatible_activations_both_iff s s).mpr rfl).1

/-! ### Repeated callable identity: reflexive, symmetric, transitive on its domain -/

/-- Declaring-scope sameness of two optional parents (the parent comparison of
    `sameRepeatedCallableIdentity`). -/
def sameParent : Option ScopeCtx → Option ScopeCtx → Bool
  | none, none => true
  | some p, some q => sameDeclaringScope p q
  | _, _ => false

/-- The builtin an algorithm is, if it is one. -/
def asBuiltin? : Algorithm → Option Builtin
  | .builtin b => some b
  | _ => none

/-- The comparison of two non-builtin algorithms. -/
def identityCore (a b : Algorithm) : Bool :=
  a.declarationId == b.declarationId && sameParent a.parent b.parent &&
    compatibleActivations a.parent b.parent && compatibleActivations b.parent a.parent

/-- `sameRepeatedCallableIdentity` in two layers: builtins by their tag, two non-builtins by
    `identityCore`, a builtin and a non-builtin never. -/
theorem same_identity_eq (a b : Algorithm) :
    sameRepeatedCallableIdentity a b =
      match asBuiltin? a, asBuiltin? b with
      | some x, some y => x == y
      | none, none => identityCore a b
      | _, _ => false := by
  cases a <;> cases b <;> rfl

theorem same_parent_refl (p : Option ScopeCtx) : sameParent p p = true := by
  cases p <;> simp [sameParent, same_declaring_scope_refl]

theorem same_parent_symm (p q : Option ScopeCtx) : sameParent p q = sameParent q p := by
  cases p <;> cases q <;> simp [sameParent, same_declaring_scope_symm]

theorem same_parent_trans (p q r : Option ScopeCtx)
    (h1 : p.map idProfile = q.map idProfile) (h2 : q.map idProfile = r.map idProfile)
    (hpq : sameParent p q = true) (hqr : sameParent q r = true) : sameParent p r = true := by
  rcases p with _ | p <;> rcases q with _ | q <;> rcases r with _ | r <;>
    simp_all [sameParent]
  exact same_declaring_scope_trans p q r (h1.trans h2.symm) h2 hpq hqr

theorem identity_core_refl (a : Algorithm) : identityCore a a = true := by
  simp [identityCore, same_parent_refl, compatible_activations_refl]

theorem identity_core_symm (a b : Algorithm) : identityCore a b = identityCore b a := by
  simp only [identityCore]
  rw [beq_comm_of_lawful a.declarationId, same_parent_symm a.parent]
  cases compatibleActivations a.parent b.parent <;> cases compatibleActivations b.parent a.parent <;>
    simp

/-- The parent chain's id profile: the transitivity DOMAIN of callable identity. -/
def parentProfile (a : Algorithm) : Option (List Bool) := a.parent.map idProfile

theorem identity_core_trans (a b c : Algorithm)
    (h1 : parentProfile a = parentProfile b) (h2 : parentProfile b = parentProfile c)
    (hab : identityCore a b = true) (hbc : identityCore b c = true) : identityCore a c = true := by
  simp only [identityCore, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
  obtain ⟨⟨⟨d1, s1⟩, c1⟩, c1'⟩ := hab
  obtain ⟨⟨⟨d2, s2⟩, c2⟩, c2'⟩ := hbc
  have e1 := (compatible_activations_both_iff a.parent b.parent).mp ⟨c1, c1'⟩
  have e2 := (compatible_activations_both_iff b.parent c.parent).mp ⟨c2, c2'⟩
  have e := (compatible_activations_both_iff a.parent c.parent).mpr (e1.trans e2)
  exact ⟨⟨⟨d1.trans d2, same_parent_trans _ _ _ h1 h2 s1 s2⟩, e.1⟩, e.2⟩

/-- REFLEXIVITY of repeated callable identity, for every algorithm. -/
theorem same_identity_refl (a : Algorithm) : sameRepeatedCallableIdentity a a = true := by
  rw [same_identity_eq]
  cases h : asBuiltin? a <;> simp [identity_core_refl]

/-- SYMMETRY of repeated callable identity, for every pair of algorithms. -/
theorem same_identity_symm (a b : Algorithm) :
    sameRepeatedCallableIdentity a b = sameRepeatedCallableIdentity b a := by
  rw [same_identity_eq, same_identity_eq]
  cases asBuiltin? a <;> cases asBuiltin? b <;> simp [identity_core_symm, beq_comm_of_lawful]

/-- TRANSITIVITY of repeated callable identity on its DOMAIN: three algorithms whose parent
    chains have the same id profile (`parentProfile`; builtins and parentless algorithms
    have profile `none`). -/
theorem same_identity_trans (a b c : Algorithm)
    (h1 : parentProfile a = parentProfile b) (h2 : parentProfile b = parentProfile c)
    (hab : sameRepeatedCallableIdentity a b = true) (hbc : sameRepeatedCallableIdentity b c = true) :
    sameRepeatedCallableIdentity a c = true := by
  rw [same_identity_eq] at hab hbc ⊢
  cases ha : asBuiltin? a <;> cases hb : asBuiltin? b <;> cases hc : asBuiltin? c <;>
    simp_all [beq_iff_eq]
  exact identity_core_trans a b c (h1.trans h2.symm) h2 hab hbc

/-! ## The agreement fold over stable completed contributions (NEED-04, Option C) -/

/-- One STABLE COMPLETED contribution to a repeated name: the address the binder would bind,
    its complete counted VALUE and its CALLABLE identity, if any. -/
structure Contribution where
  address : Nat
  value : CountedResult
  callable : Option Algorithm

/-- Which comparison of NEED-04 refused a contribution: two unequal counted VALUEs (the binder's
    `badArity` under the repeated-parameter context), two different CALLABLE identities (its
    `typeMismatch`), or a callable identity MIXED with a value-only contribution (its own
    `typeMismatch`); in family mode each is a non-match. -/
inductive Conflict where
  | value
  | callable
  | mixed
  deriving DecidableEq, Repr

/-- THE PURE AGREEMENT STATE of one repeated name — the observation-level twin of the binder's
    per-name state: the representative so far and the comparison the group's FIRST contribution
    chose (the binder's own `RepeatedGroup`). -/
structure GState where
  rep : Option Contribution := none
  group : Option RepeatedGroup := none

/-- ONE OCCURRENCE against the agreement state, exactly as `NeedBinder.bindName` decides it
    (proved below: `nameStep_view`): the group's first contribution becomes its representative and
    chooses the comparison; a later callable-bearing contribution of a callable group is compared
    by identity alone, a later value-only contribution of a value group by its own counted VALUE,
    and a contribution of the opposite kind is refused as a mixture. -/
def gstep (g : GState) (c : Contribution) : Except Conflict GState :=
  match c.callable with
  | some a =>
    match g.group with
    | none => .ok { rep := some c, group := some (.callable a) }
    | some (.callable earlier) =>
      if sameRepeatedCallableIdentity earlier a then .ok g else .error .callable
    | some (.value _) => .error .mixed
  | none =>
    match g.group with
    | some (.callable _) => .error .mixed
    | some (.value anchor) => if c.value == anchor then .ok g else .error .value
    | none => .ok { rep := some c, group := some (.value c.value) }

/-- A callable-bearing occurrence against the agreement state. -/
theorem gstep_callable (g : GState) (c : Contribution) (a : Algorithm) (hc : c.callable = some a) :
    gstep g c = match g.group with
      | none => .ok { rep := some c, group := some (.callable a) }
      | some (.callable earlier) =>
        if sameRepeatedCallableIdentity earlier a then .ok g else .error .callable
      | some (.value _) => .error .mixed := by
  simp only [gstep, hc]

/-- A value-only occurrence against the agreement state. -/
theorem gstep_value (g : GState) (c : Contribution) (hc : c.callable = none) :
    gstep g c = match g.group with
      | some (.callable _) => .error .mixed
      | some (.value anchor) => if c.value == anchor then .ok g else .error .value
      | none => .ok { rep := some c, group := some (.value c.value) } := by
  simp only [gstep, hc]

/-- The agreement state after the contributions `cs`, in written order; the first refused
    contribution ends the fold. -/
def gfold (g : GState) : List Contribution → Except Conflict GState
  | [] => .ok g
  | c :: cs =>
    match gstep g c with
    | .error e => .error e
    | .ok next => gfold next cs

/-- A callable identity some contribution of `l` carries. -/
def Present (l : List Contribution) (a : Algorithm) : Prop := ∃ x ∈ l, x.callable = some a

/-- A REFERENCE group: every contribution carries a callable identity, and every two of them carry
    the same identity. No VALUE is compared. -/
def ReferenceGroup (l : List Contribution) : Prop :=
  (∀ x ∈ l, x.callable.isSome = true) ∧
  ∀ x ∈ l, ∀ y ∈ l, ∀ a b, x.callable = some a → y.callable = some b →
    sameRepeatedCallableIdentity a b = true

/-- A VALUE group: no contribution carries a callable identity, and every two counted values
    (value and emitted count) are equal. -/
def ValueGroup (l : List Contribution) : Prop :=
  (∀ x ∈ l, x.callable = none) ∧ ∀ x ∈ l, ∀ y ∈ l, x.value = y.value

/-- NEED-04's DECLARATIVE GROUP PREDICATE (Option C, owner decision of 2026-12-16): the group is
    HOMOGENEOUS — either every contribution carries the same callable identity, or every
    contribution is value-only with an equal counted value. A group that mixes a callable identity
    with a value-only contribution is not compatible, whatever VALUE the callable would compute. -/
def GroupCompatible (l : List Contribution) : Prop := ReferenceGroup l ∨ ValueGroup l

/-- Every two present callable identities of a compatible group are the same identity. -/
theorem GroupCompatible.identities {l : List Contribution} (h : GroupCompatible l) :
    ∀ x ∈ l, ∀ y ∈ l, ∀ a b, x.callable = some a → y.callable = some b →
      sameRepeatedCallableIdentity a b = true := by
  rcases h with h | h
  · exact h.2
  · intro x hx y hy a b ha hb
    rw [h.1 x hx] at ha
    cases ha

/-- A compatible group with a value-only contribution has one counted VALUE. -/
theorem GroupCompatible.values {l : List Contribution} (h : GroupCompatible l)
    (hv : ∃ x ∈ l, x.callable = none) : ∀ x ∈ l, ∀ y ∈ l, x.value = y.value := by
  rcases h with h | h
  · obtain ⟨w, hw, hwn⟩ := hv
    have hs := h.1 w hw
    rw [hwn] at hs
    cases hs
  · exact h.2

/-- A compatible group is HOMOGENEOUS: its contributions all carry a callable identity, or none
    does. -/
theorem GroupCompatible.homogeneous {l : List Contribution} (h : GroupCompatible l) :
    ∀ x ∈ l, ∀ y ∈ l, x.callable.isSome = y.callable.isSome := by
  rcases h with h | h
  · intro x hx y hy
    rw [h.1 x hx, h.1 y hy]
  · intro x hx y hy
    rw [h.1 x hx, h.1 y hy]

/-- TRANSITIVITY of callable identity among the identities present in `l` (the premise the
    laws need; `callable_trans_on_of_profiles` discharges it on the identity domain). -/
def CallableTransOn (l : List Contribution) : Prop :=
  ∀ a b c, Present l a → Present l b → Present l c →
    sameRepeatedCallableIdentity a b = true → sameRepeatedCallableIdentity b c = true →
    sameRepeatedCallableIdentity a c = true

/-- The premise is met whenever every present callable identity lies in the identity domain
    with one common parent profile (for instance: all builtins, or all declared under the same
    shape of scope chain). -/
theorem callable_trans_on_of_profiles (l : List Contribution) (profile : Option (List Bool))
    (h : ∀ a, Present l a → parentProfile a = profile) : CallableTransOn l := by
  intro a b c ha hb hc hab hbc
  exact same_identity_trans a b c ((h a ha).trans (h b hb).symm) ((h b hb).trans (h c hc).symm) hab hbc

/-! ### The fold invariant -/

/-- THE FOLD INVARIANT after the contributions `seen`: the representative is the FIRST of them; the
    group has no comparison exactly when nothing was seen; a callable group's identity is present,
    and every contribution seen carries an identity the same as it; every contribution seen of a
    value group is value-only with the group's counted VALUE. -/
structure GInv (seen : List Contribution) (g : GState) : Prop where
  rep : g.rep = seen.head?
  groupNone : g.group = none ↔ seen = []
  callablePresent : ∀ i, g.group = some (.callable i) → Present seen i
  callableAll : ∀ i, g.group = some (.callable i) → ∀ x ∈ seen,
    ∃ a, x.callable = some a ∧ sameRepeatedCallableIdentity i a = true
  valueAll : ∀ v, g.group = some (.value v) → ∀ x ∈ seen, x.callable = none ∧ x.value = v

theorem ginv_empty : GInv [] {} where
  rep := rfl
  groupNone := by simp
  callablePresent := fun _ h => by cases h
  callableAll := fun _ h => by cases h
  valueAll := fun _ h => by cases h

/-- A group that has its comparison has seen a contribution. -/
theorem GInv.seen_ne_nil {seen : List Contribution} {g : GState} (hinv : GInv seen g) {gr : RepeatedGroup}
    (hgr : g.group = some gr) : seen ≠ [] := by
  intro hnil
  rw [hinv.groupNone.mpr hnil] at hgr
  cases hgr

theorem head?_append_of_ne_nil {seen : List Contribution} (hne : seen ≠ []) (c : Contribution) :
    (seen ++ [c]).head? = seen.head? := by
  cases seen with
  | nil => exact absurd rfl hne
  | cons h0 t0 => rfl

/-- One successful step keeps the invariant. -/
theorem ginv_step {seen : List Contribution} {g g' : GState} {c : Contribution} (hinv : GInv seen g)
    (hstep : gstep g c = .ok g') : GInv (seen ++ [c]) g' := by
  cases hc : c.callable with
  | some a =>
    rw [gstep_callable g c a hc] at hstep
    rcases hgr : g.group with _ | (earlier | anchor)
    · -- the group's first contribution
      rw [hgr] at hstep
      simp only [Except.ok.injEq] at hstep
      subst hstep
      have hnil : seen = [] := hinv.groupNone.mp hgr
      subst hnil
      refine ⟨rfl, by simp, ?_, ?_, ?_⟩
      · intro i hi
        simp only [Option.some.injEq, RepeatedGroup.callable.injEq] at hi
        subst hi
        exact ⟨c, by simp, hc⟩
      · intro i hi x hx
        simp only [Option.some.injEq, RepeatedGroup.callable.injEq] at hi
        subst hi
        simp only [List.nil_append, List.mem_singleton] at hx
        subst hx
        exact ⟨a, hc, same_identity_refl a⟩
      · intro v hv
        simp at hv
    · -- a later contribution of a callable group
      rw [hgr] at hstep
      simp only at hstep
      by_cases hs : sameRepeatedCallableIdentity earlier a = true
      · simp only [hs, ↓reduceIte, Except.ok.injEq] at hstep
        subst hstep
        have hne := hinv.seen_ne_nil hgr
        refine ⟨by rw [hinv.rep, head?_append_of_ne_nil hne], ?_, ?_, ?_, ?_⟩
        · rw [hgr]; simp
        · intro i hi
          obtain ⟨x, hx, hxa⟩ := hinv.callablePresent i hi
          exact ⟨x, List.mem_append_left _ hx, hxa⟩
        · intro i hi x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hinv.callableAll i hi x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            rw [hgr] at hi
            simp only [Option.some.injEq, RepeatedGroup.callable.injEq] at hi
            subst hi
            exact ⟨a, hc, hs⟩
        · intro v hv
          rw [hgr] at hv
          simp at hv
      · simp [hs] at hstep
    · -- a callable identity never joins a value group
      rw [hgr] at hstep
      simp at hstep
  | none =>
    rw [gstep_value g c hc] at hstep
    rcases hgr : g.group with _ | (earlier | anchor)
    · -- the group's first contribution
      rw [hgr] at hstep
      simp only [Except.ok.injEq] at hstep
      subst hstep
      have hnil : seen = [] := hinv.groupNone.mp hgr
      subst hnil
      refine ⟨rfl, by simp, ?_, ?_, ?_⟩
      · intro i hi
        simp at hi
      · intro i hi
        simp at hi
      · intro v hv x hx
        simp only [Option.some.injEq, RepeatedGroup.value.injEq] at hv
        subst hv
        simp only [List.nil_append, List.mem_singleton] at hx
        subst hx
        exact ⟨hc, rfl⟩
    · -- a value-only contribution never joins a callable group
      rw [hgr] at hstep
      simp at hstep
    · -- a later contribution of a value group
      rw [hgr] at hstep
      simp only at hstep
      by_cases hv : (c.value == anchor) = true
      · simp only [hv, ↓reduceIte, Except.ok.injEq] at hstep
        subst hstep
        have hne := hinv.seen_ne_nil hgr
        refine ⟨by rw [hinv.rep, head?_append_of_ne_nil hne], ?_, ?_, ?_, ?_⟩
        · rw [hgr]; simp
        · intro i hi
          rw [hgr] at hi
          simp at hi
        · intro i hi
          rw [hgr] at hi
          simp at hi
        · intro w hw x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hinv.valueAll w hw x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            rw [hgr] at hw
            simp only [Option.some.injEq, RepeatedGroup.value.injEq] at hw
            subst hw
            exact ⟨hc, by simpa using hv⟩
      · simp [hv] at hstep

/-- The fold keeps the invariant. -/
theorem ginv_fold : ∀ (seen : List Contribution) (g : GState) (cs : List Contribution) (r : GState),
    GInv seen g → gfold g cs = .ok r → GInv (seen ++ cs) r
  | seen, g, [], r, hinv, h => by simp [gfold] at h; subst h; simpa using hinv
  | seen, g, c :: cs, r, hinv, h => by
    simp only [gfold] at h
    split at h
    · cases h
    · rename_i next hstep
      have := ginv_fold (seen ++ [c]) next cs r (ginv_step hinv hstep) h
      simpa using this

/-! ### The laws on the stable domain -/

/-- A SUCCESSFUL FOLD IS HOMOGENEOUS, for every identity whatever its domain: the contributions all
    carry a callable identity, or none does. A mixture never binds, in any order and at any number
    of occurrences. -/
theorem gfold_ok_homogeneous (L : List Contribution) (r : GState) (h : gfold {} L = .ok r) :
    ∀ x ∈ L, ∀ y ∈ L, x.callable.isSome = y.callable.isSome := by
  have hinv := ginv_fold [] {} L r ginv_empty h
  simp only [List.nil_append] at hinv
  intro x hx y hy
  rcases hgr : r.group with _ | (i | v)
  · have hnil := hinv.groupNone.mp hgr
    subst hnil
    cases hx
  · obtain ⟨a, ha, -⟩ := hinv.callableAll i hgr x hx
    obtain ⟨b, hb, -⟩ := hinv.callableAll i hgr y hy
    rw [ha, hb]
    rfl
  · rw [(hinv.valueAll v hgr x hx).1, (hinv.valueAll v hgr y hy).1]

/-- A successful fold over a group with a value-only contribution is a VALUE group — no identity
    premise is needed, for no identity is compared. -/
theorem gfold_ok_value_group (L : List Contribution) (r : GState) (h : gfold {} L = .ok r)
    (hv : ∃ x ∈ L, x.callable = none) : ValueGroup L := by
  have hinv := ginv_fold [] {} L r ginv_empty h
  simp only [List.nil_append] at hinv
  obtain ⟨w, hw, hwn⟩ := hv
  rcases hgr : r.group with _ | (i | v)
  · have hnil := hinv.groupNone.mp hgr
    subst hnil
    cases hw
  · obtain ⟨a, ha, -⟩ := hinv.callableAll i hgr w hw
    rw [hwn] at ha
    cases ha
  · exact ⟨fun x hx => (hinv.valueAll v hgr x hx).1,
      fun x hx y hy => (hinv.valueAll v hgr x hx).2.trans (hinv.valueAll v hgr y hy).2.symm⟩

/-- RESULT 1 (the forward half): a successful fold is a compatible group, on the identity domain
    `CallableTransOn`. -/
theorem gfold_ok_compatible (L : List Contribution) (hT : CallableTransOn L) (r : GState)
    (h : gfold {} L = .ok r) : GroupCompatible L := by
  have hinv := ginv_fold [] {} L r ginv_empty h
  simp only [List.nil_append] at hinv
  rcases hgr : r.group with _ | (i | v)
  · have hnil := hinv.groupNone.mp hgr
    subst hnil
    exact Or.inl ⟨fun _ hx => (by cases hx), fun _ hx => (by cases hx)⟩
  · left
    have hpi := hinv.callablePresent i hgr
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, -⟩ := hinv.callableAll i hgr x hx
      simp [ha]
    · intro x hx y hy a b ha hb
      obtain ⟨a', ha', hsa⟩ := hinv.callableAll i hgr x hx
      obtain ⟨b', hb', hsb⟩ := hinv.callableAll i hgr y hy
      rw [ha] at ha'
      cases ha'
      rw [hb] at hb'
      cases hb'
      exact hT a i b ⟨x, hx, ha⟩ hpi ⟨y, hy, hb⟩ (by rw [same_identity_symm]; exact hsa) hsb
  · right
    exact ⟨fun x hx => (hinv.valueAll v hgr x hx).1,
      fun x hx y hy => (hinv.valueAll v hgr x hx).2.trans (hinv.valueAll v hgr y hy).2.symm⟩

/-- Success from a compatible group: every step of the fold succeeds. -/
theorem gfold_ok_of_compatible (L : List Contribution) (hL : GroupCompatible L) :
    ∀ (seen : List Contribution) (g : GState) (cs : List Contribution), GInv seen g →
      (∀ x ∈ seen, x ∈ L) → (∀ x ∈ cs, x ∈ L) → ∃ r, gfold g cs = .ok r
  | _, g, [], _, _, _ => ⟨g, rfl⟩
  | seen, g, c :: cs, hinv, hseen, hcs => by
    have hcL : c ∈ L := hcs c List.mem_cons_self
    have step : ∃ next, gstep g c = .ok next := by
      cases hc : c.callable with
      | some a =>
        rw [gstep_callable g c a hc]
        rcases hgr : g.group with _ | (earlier | anchor)
        · exact ⟨_, rfl⟩
        · obtain ⟨x, hx, hxa⟩ := hinv.callablePresent earlier hgr
          have hsame := hL.identities x (hseen x hx) c hcL earlier a hxa hc
          simp only [hsame, ↓reduceIte]
          exact ⟨_, rfl⟩
        · -- a value group saw a value-only contribution; a compatible group with `c` has none
          exfalso
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil seen (hinv.seen_ne_nil hgr)
          have h1 := (hinv.valueAll anchor hgr x hx).1
          have h2 := hL.homogeneous x (hseen x hx) c hcL
          rw [h1, hc] at h2
          simp at h2
      | none =>
        rw [gstep_value g c hc]
        rcases hgr : g.group with _ | (earlier | anchor)
        · exact ⟨_, rfl⟩
        · -- a callable group saw an identity; a compatible group with `c` has none
          exfalso
          obtain ⟨x, hx, hxa⟩ := hinv.callablePresent earlier hgr
          have h2 := hL.homogeneous x (hseen x hx) c hcL
          rw [hxa, hc] at h2
          simp at h2
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil seen (hinv.seen_ne_nil hgr)
          have hxv := (hinv.valueAll anchor hgr x hx).2
          have heq := hL.values ⟨c, hcL, hc⟩ c hcL x (hseen x hx)
          simp only [heq, hxv, beq_self_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
    obtain ⟨next, hnext⟩ := step
    obtain ⟨r, hr⟩ := gfold_ok_of_compatible L hL (seen ++ [c]) next cs (ginv_step hinv hnext)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hseen x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hcL)
      (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    exact ⟨r, by simp only [gfold, hnext]; exact hr⟩

/-- RESULT 1: NEED-04 STABLE-DOMAIN CORRECTNESS — the agreement fold succeeds exactly when the
    declarative HOMOGENEOUS group predicate holds, on the identity domain. -/
theorem gfold_ok_iff_compatible (L : List Contribution) (hT : CallableTransOn L) :
    (∃ r, gfold {} L = .ok r) ↔ GroupCompatible L :=
  ⟨fun ⟨r, hr⟩ => gfold_ok_compatible L hT r hr,
   fun h => gfold_ok_of_compatible L h [] {} L ginv_empty (fun _ hx => by cases hx) (fun _ hx => hx)⟩

theorem group_compatible_perm {l l' : List Contribution} (hp : l.Perm l') (h : GroupCompatible l) :
    GroupCompatible l' := by
  rcases h with h | h
  · exact Or.inl ⟨fun x hx => h.1 x (hp.mem_iff.mpr hx),
      fun x hx y hy => h.2 x (hp.mem_iff.mpr hx) y (hp.mem_iff.mpr hy)⟩
  · exact Or.inr ⟨fun x hx => h.1 x (hp.mem_iff.mpr hx),
      fun x hx y hy => h.2 x (hp.mem_iff.mpr hx) y (hp.mem_iff.mpr hy)⟩

theorem callable_trans_on_perm {l l' : List Contribution} (hp : l.Perm l') (h : CallableTransOn l) :
    CallableTransOn l' := by
  intro a b c ha hb hc
  have pres : ∀ x, Present l' x → Present l x := fun x ⟨y, hy, hyx⟩ => ⟨y, hp.mem_iff.mpr hy, hyx⟩
  exact h a b c (pres a ha) (pres b hb) (pres c hc)

/-- RESULT 2: STABLE SATISFIABILITY IS PERMUTATION INVARIANT — a permutation of the same stable
    contributions succeeds exactly when the original does. Nothing more: the demand schedule,
    which failure is reached first and its category are not invariant. -/
theorem gfold_satisfiable_perm (L L' : List Contribution) (hp : L.Perm L') (hT : CallableTransOn L) :
    (∃ r, gfold {} L = .ok r) ↔ (∃ r, gfold {} L' = .ok r) := by
  rw [gfold_ok_iff_compatible L hT, gfold_ok_iff_compatible L' (callable_trans_on_perm hp hT)]
  exact ⟨group_compatible_perm hp, group_compatible_perm hp.symm⟩

/-- RESULT 3: THE ORIGINAL REPRESENTATIVE — for a fixed written order the representative is the
    FIRST contribution: one supplied contribution, carrying its own address, counted VALUE and
    CALLABLE together — never a pairing of one contribution's identity with another's VALUE. -/
theorem gfold_rep_first (c : Contribution) (cs : List Contribution) (r : GState)
    (h : gfold {} (c :: cs) = .ok r) : r.rep = some c := by
  have hinv := ginv_fold [] {} (c :: cs) r ginv_empty h
  simp only [List.nil_append] at hinv
  rw [hinv.rep]
  rfl

theorem gfold_rep_mem (c : Contribution) (cs : List Contribution) (r : GState)
    (h : gfold {} (c :: cs) = .ok r) : ∃ x ∈ c :: cs, r.rep = some x :=
  ⟨c, List.mem_cons_self, gfold_rep_first c cs r h⟩

/-- The representative has a callable identity iff some contribution has — and then, the group
    being homogeneous, every contribution has (`gfold_ok_homogeneous`). -/
theorem gfold_rep_callable_isSome_iff (c : Contribution) (cs : List Contribution) (r : GState)
    (h : gfold {} (c :: cs) = .ok r) (x : Contribution) (hx : r.rep = some x) :
    x.callable.isSome = true ↔ ∃ y ∈ c :: cs, y.callable.isSome = true := by
  rw [gfold_rep_first c cs r h] at hx
  cases hx
  constructor
  · intro hs
    exact ⟨c, List.mem_cons_self, hs⟩
  · rintro ⟨y, hy, hys⟩
    rw [gfold_ok_homogeneous (c :: cs) r h c List.mem_cons_self y hy]
    exact hys

/-- RESULT 4 (the value half): VALUE PRESERVATION OF A VALUE GROUP — when some contribution is
    value-only, every successful order binds a representative of the SAME counted VALUE. No
    identity premise is needed: such a group compares no identity. -/
theorem gfold_perm_preserves_value_of_value_group (c d : Contribution) (cs ds : List Contribution)
    (hp : (c :: cs).Perm (d :: ds)) (hv : ∃ x ∈ c :: cs, x.callable = none) (r r' : GState)
    (h : gfold {} (c :: cs) = .ok r) (h' : gfold {} (d :: ds) = .ok r') :
    ∃ x y, r.rep = some x ∧ r'.rep = some y ∧ x.value = y.value := by
  have hgroup := gfold_ok_value_group (c :: cs) r h hv
  exact ⟨c, d, gfold_rep_first c cs r h, gfold_rep_first d ds r' h',
    hgroup.2 c List.mem_cons_self d (hp.mem_iff.mpr List.mem_cons_self)⟩

/-- The explicit COHERENCE premise a reference group needs for VALUE preservation: contributions of
    the same identity have the same counted VALUE. NEED-04 never checks it. -/
def Coherent (l : List Contribution) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ a b, x.callable = some a → y.callable = some b →
    sameRepeatedCallableIdentity a b = true → x.value = y.value

/-- RESULT 4 (the reference half): under the COHERENCE premise every successful order binds a
    representative of the same counted VALUE; without it a reference group may bind
    representatives of different VALUEs (`RepeatedNameGuards`: the equal-identity, unequal-VALUE
    witness). -/
theorem gfold_perm_preserves_value_of_coherent (c d : Contribution) (cs ds : List Contribution)
    (hp : (c :: cs).Perm (d :: ds)) (hT : CallableTransOn (c :: cs)) (hcoh : Coherent (c :: cs))
    (r r' : GState) (h : gfold {} (c :: cs) = .ok r) (h' : gfold {} (d :: ds) = .ok r') :
    ∃ x y, r.rep = some x ∧ r'.rep = some y ∧ x.value = y.value := by
  by_cases hv : ∃ x ∈ c :: cs, x.callable = none
  · exact gfold_perm_preserves_value_of_value_group c d cs ds hp hv r r' h h'
  · have hcomp := gfold_ok_compatible (c :: cs) hT r h
    have hd : d ∈ c :: cs := hp.mem_iff.mpr List.mem_cons_self
    have callableOf : ∀ z ∈ c :: cs, ∃ a, z.callable = some a := by
      intro z hz
      cases hzc : z.callable with
      | none => exact absurd ⟨z, hz, hzc⟩ hv
      | some a => exact ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := callableOf c List.mem_cons_self
    obtain ⟨b, hb⟩ := callableOf d hd
    exact ⟨c, d, gfold_rep_first c cs r h, gfold_rep_first d ds r' h',
      hcoh c List.mem_cons_self d hd a b ha hb (hcomp.identities c List.mem_cons_self d hd a b ha hb)⟩

/-- PERMUTATION PRESERVES IDENTITY AND AVAILABILITY of a successful binding's representative:
    callable availability and callable identity (up to `sameRepeatedCallableIdentity`). -/
theorem gfold_perm_preserves_identity (c d : Contribution) (cs ds : List Contribution)
    (hp : (c :: cs).Perm (d :: ds)) (hT : CallableTransOn (c :: cs)) (r r' : GState)
    (h : gfold {} (c :: cs) = .ok r) (h' : gfold {} (d :: ds) = .ok r') :
    ∃ x y, r.rep = some x ∧ r'.rep = some y ∧ x.callable.isSome = y.callable.isSome ∧
      (∀ a b, x.callable = some a → y.callable = some b → sameRepeatedCallableIdentity a b = true) := by
  have hcomp := gfold_ok_compatible (c :: cs) hT r h
  have hd : d ∈ c :: cs := hp.mem_iff.mpr List.mem_cons_self
  exact ⟨c, d, gfold_rep_first c cs r h, gfold_rep_first d ds r' h',
    hcomp.homogeneous c List.mem_cons_self d hd,
    fun a b ha hb => hcomp.identities c List.mem_cons_self d hd a b ha hb⟩

/-- A MIXTURE IS REFUSED IN EITHER ORDER, whatever the two VALUEs are: a callable identity and a
    value-only contribution never agree, even when the callable would compute the very counted
    VALUE the other one has. No premise relates `x.value` and `z.value`. -/
theorem gfold_mixture_is_refused (x z : Contribution) (a : Algorithm)
    (hx : x.callable = some a) (hz : z.callable = none) :
    gfold {} [x, z] = .error .mixed ∧ gfold {} [z, x] = .error .mixed := by
  constructor <;> simp [gfold, gstep, hx, hz]

/-- TWO REFERENCES TO ONE CALLABLE COMPARE IDENTITY ALONE: they agree whatever their two VALUEs
    are, and the group binds the FIRST of them. No premise relates `x.value` and `y.value`. -/
theorem gfold_same_identity_ignores_value (x y : Contribution) (a : Algorithm)
    (hx : x.callable = some a) (hy : y.callable = some a) :
    gfold {} [x, y] = .ok { rep := some x, group := some (.callable a) } := by
  simp [gfold, gstep, hx, hy, same_identity_refl]

/-! ## The production traversal computes the fold -/

/-- STABLE OBSERVATIONS of a capability record on the cells `cells`, along an invariant `Inv` of
    the semantic state: every VALUE demand and CALLABLE projection of such a cell returns the
    cell's FIXED observation `obs` and re-establishes `Inv`. This is the "stable completed
    contribution" domain: it does NOT hold of a cell whose first demand fails, depends on the
    state, or is still suspended with a state-dependent outcome. -/
structure Stable (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (cells : List Nat) : Prop where
  value : ∀ a ∈ cells, ∀ s, Inv s → ∃ t, runEval (k.value a) s = (.ok (obs a).1, t) ∧ Inv t
  callable : ∀ a ∈ cells, ∀ s, Inv s → ∃ t, runEval (k.callable a) s = (.ok (obs a).2, t) ∧ Inv t
  /-- The WHOLE-VALUE read repeated-name agreement compares (issue #204) returns the same fixed
      observation: a stable contribution's value is concrete, so materializing it is the value. -/
  whole : ∀ a ∈ cells, ∀ s, Inv s → ∃ t, runEval (k.whole a) s = (.ok (obs a).1, t) ∧ Inv t

/-- The contribution a stable cell makes. -/
def contrib (obs : Nat → CountedResult × Option Algorithm) (a : Nat) : Contribution :=
  ⟨a, (obs a).1, (obs a).2⟩

/-- How a mismatch surfaces: the family's non-match, or the refusing comparison's ordinary error. -/
def conflictOutcome (name : Ident) (c : Conflict) (family : Bool) : Except Error (Option NeedBindState) :=
  if family then .ok none
  else match c with
    | .value => .error (Error.withContext (repeatedParameterContext name) Error.badArity)
    | .callable => .error (Error.typeMismatch "Repeated bind equality requires the same callable identity")
    | .mixed => .error (Error.typeMismatch "Repeated bind equality cannot mix a callable identity with a value")

/-- LOCAL pure form of one `NeedBinder.bindName` occurrence over fixed observations (NEED-04,
    Option C); proved to be the production run by `name_step_production`. -/
def nameStep (obs : Nat → CountedResult × Option Algorithm) (repeated : List Ident) (family : Bool)
    (state : NeedBindState) (name : Ident) (address : Nat) : Except Error (Option NeedBindState) :=
  if repeated.contains name then
    match (obs address).2 with
    | some identity =>
      match state.groupOf name with
      | none => .ok (some (state.withFirst name address (.callable identity)))
      | some (.callable earlier) =>
        if sameRepeatedCallableIdentity earlier identity = true then .ok (some state)
        else conflictOutcome name .callable family
      | some (.value _) => conflictOutcome name .mixed family
    | none =>
      match state.groupOf name with
      | some (.callable _) => conflictOutcome name .mixed family
      | some (.value anchor) =>
        if ((obs address).1 == anchor) = true then .ok (some state)
        else conflictOutcome name .value family
      | none => .ok (some (state.withFirst name address (.value (obs address).1)))
  else .ok (some (state.withPlain name address))

/-- ONE OCCURRENCE, production: on stable cells the generic core's `bindName` (hence the
    production `bindNeedName`) returns exactly `nameStep`. -/
theorem name_step_production (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (cells : List Nat) (hk : Stable k Inv obs cells)
    (name : Ident) (address : Nat) (repeated : List Ident) (bound : NeedBindState) (family : Bool)
    (s : EvalState) (ha : address ∈ cells) (hs : Inv s) :
    ∃ t, Inv t ∧ runEval (NeedBinder.bindName k name address repeated bound family) s
      = (.ofExcept (nameStep obs repeated family bound name address), t) := by
  by_cases hr : repeated.contains name = true
  · rw [repeated_name_binding k name address repeated bound family s hr]
    obtain ⟨t1, h1, i1⟩ := hk.callable address ha s hs
    rw [h1]
    cases hc : (obs address).2 with
    | some identity =>
      refine ⟨t1, i1, ?_⟩
      simp only [nameStep, hr, hc, ↓reduceIte, conflictOutcome]
      rcases bound.groupOf name with _ | (earlier | anchor)
      · rfl
      · by_cases hsame : sameRepeatedCallableIdentity earlier identity = true <;> cases family <;> simp [hsame]
      · cases family <;> rfl
    | none =>
      simp only
      rcases hg : bound.groupOf name with _ | (earlier | anchor)
      · obtain ⟨t2, h2, i2⟩ := hk.whole address ha t1 i1
        exact ⟨t2, i2, by simp only [h2, nameStep, hr, hc, hg, ↓reduceIte, EvalOutcome.ofExcept_ok]⟩
      · exact ⟨t1, i1, by simp only [nameStep, hr, hc, hg, ↓reduceIte, conflictOutcome]; cases family <;> rfl⟩
      · obtain ⟨t2, h2, i2⟩ := hk.whole address ha t1 i1
        refine ⟨t2, i2, ?_⟩
        simp only [h2, nameStep, hr, hc, hg, ↓reduceIte, conflictOutcome]
        by_cases hv : ((obs address).1 == anchor) = true <;> cases family <;> simp [hv]
  · have hr' : repeated.contains name = false := by simpa using hr
    rw [BinderCore.core_plain_name_is_pure k name address repeated bound family hr']
    exact ⟨s, hs, by simp only [runEval_pure, nameStep, hr', Bool.false_eq_true, ↓reduceIte,
      EvalOutcome.ofExcept_ok]⟩

/-- LOCAL pure form of a flat level of name patterns over fixed observations: the occurrences
    in written order, the first non-match or failure ending the level. -/
def flatBind (obs : Nat → CountedResult × Option Algorithm) (repeated : List Ident) (family : Bool) :
    NeedBindState → List (Ident × Nat) → Except Error (Option NeedBindState)
  | bound, [] => .ok (some bound)
  | bound, (n, a) :: rest =>
    match nameStep obs repeated family bound n a with
    | .ok (some next) => flatBind obs repeated family next rest
    | other => other

/-- The name patterns of a flat level. -/
def namePatterns (pairs : List (Ident × Nat)) : List NeedPattern := pairs.map (fun p => NeedPattern.bind p.1)

/-- Its supplied cells, one per pattern. -/
def cellSources (pairs : List (Ident × Nat)) : List (NeedSource Nat) := pairs.map (fun p => NeedSource.cell p.2)

/-- A FLAT LEVEL, production: the generic core's `bindSources` over a flat level of name
    patterns, each from its supplied stable cell, returns exactly `flatBind`. -/
theorem flat_level_is_flatBind (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (cells : List Nat) (hk : Stable k Inv obs cells)
    (repeated : List Ident) (family : Bool) :
    ∀ (pairs : List (Ident × Nat)) (bound : NeedBindState) (s : EvalState),
      (∀ p ∈ pairs, p.2 ∈ cells) → Inv s →
      ∃ t, Inv t ∧ runEval (NeedBinder.bindSources k (namePatterns pairs) (cellSources pairs) repeated bound family) s
        = (.ofExcept (flatBind obs repeated family bound pairs), t)
  | [], bound, s, _, hs => ⟨s, hs, rfl⟩
  | (n, a) :: rest, bound, s, hp, hs => by
      have ha : a ∈ cells := hp (n, a) List.mem_cons_self
      obtain ⟨t1, i1, h1⟩ := name_step_production k Inv obs cells hk n a repeated bound family s ha hs
      simp only [namePatterns, cellSources, List.map_cons, NeedBinder.bindSources, List.headD_cons,
        List.tail_cons, NeedBinder.sourceAddress, runEval_bind, runEval_pure, thenRun_ok, NeedBinder.bindOne]
      rw [h1]
      cases hns : nameStep obs repeated family bound n a with
      | error e => exact ⟨t1, i1, by simp [flatBind, hns]⟩
      | ok r =>
        cases r with
        | none => exact ⟨t1, i1, by simp [flatBind, hns]⟩
        | some next =>
          obtain ⟨t, it, ht⟩ := flat_level_is_flatBind k Inv obs cells hk repeated family rest next t1
            (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) i1
          refine ⟨t, it, ?_⟩
          simp only [namePatterns, cellSources] at ht
          simp only [EvalOutcome.ofExcept_ok, thenRun_ok]
          rw [ht]
          simp [flatBind, hns]

/-! ### Each repeated name's binding is its own `gfold` over its own occurrences -/

/-- The occurrences of `X` in a flat level, in written order. -/
def occ (X : Ident) (pairs : List (Ident × Nat)) : List Nat :=
  (pairs.filter (fun p => p.1 == X)).map Prod.snd

theorem occ_cons (X n : Ident) (a : Nat) (rest : List (Ident × Nat)) :
    occ X ((n, a) :: rest) = if n = X then a :: occ X rest else occ X rest := by
  by_cases h : n = X <;> simp [occ, h]

/-- The observation-level VIEW of a binder state at one name: its representative's contribution
    and the comparison its group chose. -/
def view (obs : Nat → CountedResult × Option Algorithm) (state : NeedBindState) (X : Ident) : GState where
  rep := (lookupAssoc X state.bound).map (contrib obs)
  group := state.groupOf X

theorem view_empty (obs : Nat → CountedResult × Option Algorithm) (X : Ident) : view obs {} X = {} := rfl

theorem withFirst_bound (state : NeedBindState) (n : Ident) (a : Nat) (group : RepeatedGroup) :
    (state.withFirst n a group).bound = state.bound.rebind n a := rfl

/-- The view of a name whose group just received its first contribution. -/
theorem view_withFirst_self (obs : Nat → CountedResult × Option Algorithm) (state : NeedBindState)
    (n : Ident) (a : Nat) (group : RepeatedGroup) :
    view obs (state.withFirst n a group) n = { rep := some (contrib obs a), group := some group } := by
  simp [view, withFirst_bound, NeedEnv.rebind, BinderCorrespondence.lookupAssoc_rebind,
    BinderCorrespondence.groupOf_withFirst]

theorem view_withFirst_other (obs : Nat → CountedResult × Option Algorithm) (state : NeedBindState)
    (n X : Ident) (a : Nat) (group : RepeatedGroup) (hX : X ≠ n) :
    view obs (state.withFirst n a group) X = view obs state X := by
  simp [view, withFirst_bound, NeedEnv.rebind, BinderCorrespondence.lookupAssoc_rebind,
    BinderCorrespondence.groupOf_withFirst, hX]

theorem view_withPlain_other (obs : Nat → CountedResult × Option Algorithm) (state : NeedBindState)
    (n X : Ident) (a : Nat) (hX : X ≠ n) : view obs (state.withPlain n a) X = view obs state X := by
  simp [view, NeedBindState.withPlain, NeedEnv.rebind, BinderCorrespondence.lookupAssoc_rebind, hX,
    NeedBindState.groupOf]

/-- THE PRODUCTION VERDICT OF A REPEATED OCCURRENCE IS `gstep` OF ITS VIEW: when `gstep` accepts,
    the occurrence binds, its name's view becomes `gstep`'s state and every other name's view is
    unchanged; when `gstep` refuses, the occurrence's outcome is that conflict's. -/
theorem nameStep_view (obs : Nat → CountedResult × Option Algorithm) (repeated : List Ident)
    (family : Bool) (state : NeedBindState) (n : Ident) (a : Nat) (hr : repeated.contains n = true) :
    (∀ g', gstep (view obs state n) (contrib obs a) = .ok g' →
      ∃ next, nameStep obs repeated family state n a = .ok (some next) ∧ view obs next n = g' ∧
        ∀ X, X ≠ n → view obs next X = view obs state X) ∧
    (∀ c, gstep (view obs state n) (contrib obs a) = .error c →
      nameStep obs repeated family state n a = conflictOutcome n c family) := by
  have hgroup : (view obs state n).group = state.groupOf n := rfl
  have hvalue : (contrib obs a).value = (obs a).1 := rfl
  cases hc : (obs a).2 with
  | some identity =>
    have hca : (contrib obs a).callable = some identity := hc
    rw [gstep_callable _ _ identity hca, hgroup]
    simp only [nameStep, hr, hc, ↓reduceIte]
    rcases hg : state.groupOf n with _ | (earlier | anchor)
    · refine ⟨?_, fun c h => by simp at h⟩
      intro g' hg'
      simp only [Except.ok.injEq] at hg'
      subst hg'
      exact ⟨_, rfl, view_withFirst_self obs state n a _, fun X hX => view_withFirst_other obs state n X a _ hX⟩
    · by_cases hsame : sameRepeatedCallableIdentity earlier identity = true
      · simp only [hsame, ↓reduceIte]
        refine ⟨?_, fun c h => by simp at h⟩
        intro g' hg'
        simp only [Except.ok.injEq] at hg'
        subst hg'
        exact ⟨state, rfl, rfl, fun _ _ => rfl⟩
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun g' h => by simp at h, ?_⟩
        intro c h
        simp only [Except.error.injEq] at h
        subst h
        rfl
    · refine ⟨fun g' h => by simp at h, ?_⟩
      intro c h
      simp only [Except.error.injEq] at h
      subst h
      rfl
  | none =>
    have hca : (contrib obs a).callable = none := hc
    rw [gstep_value _ _ hca, hgroup, hvalue]
    simp only [nameStep, hr, hc, ↓reduceIte]
    rcases hg : state.groupOf n with _ | (earlier | anchor)
    · refine ⟨?_, fun c h => by simp at h⟩
      intro g' hg'
      simp only [Except.ok.injEq] at hg'
      subst hg'
      exact ⟨_, rfl, view_withFirst_self obs state n a _, fun X hX => view_withFirst_other obs state n X a _ hX⟩
    · refine ⟨fun g' h => by simp at h, ?_⟩
      intro c h
      simp only [Except.error.injEq] at h
      subst h
      rfl
    · by_cases hv : ((obs a).1 == anchor) = true
      · simp only [hv, ↓reduceIte]
        refine ⟨?_, fun c h => by simp at h⟩
        intro g' hg'
        simp only [Except.ok.injEq] at hg'
        subst hg'
        exact ⟨state, rfl, rfl, fun _ _ => rfl⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun g' h => by simp at h, ?_⟩
        intro c h
        simp only [Except.error.injEq] at h
        subst h
        rfl

/-- A conflict outcome never continues the level. -/
theorem conflictOutcome_stops (name : Ident) (c : Conflict) (family : Bool) (next : NeedBindState) :
    conflictOutcome name c family ≠ .ok (some next) := by
  unfold conflictOutcome
  cases family <;> cases c <;> simp

/-- A non-repeated name never changes a repeated name's view. -/
theorem nameStep_plain_view (obs : Nat → CountedResult × Option Algorithm) (repeated : List Ident)
    (family : Bool) (state : NeedBindState) (n : Ident) (a : Nat) (hr : repeated.contains n = false) :
    nameStep obs repeated family state n a = .ok (some (state.withPlain n a)) := by
  simp only [nameStep, hr, Bool.false_eq_true, ↓reduceIte]

/-- SOUNDNESS OF THE PROJECTION: when the flat level binds, every repeated name's final view is
    its own `gfold` over its own occurrences, from its view before the level. -/
theorem flatBind_per_name (obs : Nat → CountedResult × Option Algorithm) (repeated : List Ident)
    (family : Bool) :
    ∀ (pairs : List (Ident × Nat)) (bound env : NeedBindState),
      flatBind obs repeated family bound pairs = .ok (some env) → ∀ X, repeated.contains X = true →
        gfold (view obs bound X) ((occ X pairs).map (contrib obs)) = .ok (view obs env X)
  | [], bound, env, h, X, _ => by
      simp [flatBind] at h; subst h; rfl
  | (n, a) :: rest, bound, env, h, X, hX => by
      simp only [flatBind] at h
      by_cases hrn : repeated.contains n = true
      · obtain ⟨hok, herr⟩ := nameStep_view obs repeated family bound n a hrn
        cases hg : gstep (view obs bound n) (contrib obs a) with
        | error c =>
          rw [herr c hg] at h
          unfold conflictOutcome at h
          cases family <;> cases c <;> simp at h
        | ok g' =>
          obtain ⟨next, hns, hv, hother⟩ := hok g' hg
          rw [hns] at h
          have ih := flatBind_per_name obs repeated family rest next env h X hX
          rw [occ_cons]
          by_cases hnX : n = X
          · subst hnX
            simp only [↓reduceIte, List.map_cons, gfold, hg]
            rw [← hv]; exact ih
          · simp only [hnX, ↓reduceIte]
            rw [← hother X (Ne.symm hnX)]; exact ih
      · have hrn' : repeated.contains n = false := by simpa using hrn
        rw [nameStep_plain_view obs repeated family bound n a hrn'] at h
        have ih := flatBind_per_name obs repeated family rest _ env h X hX
        have hnX : n ≠ X := by intro he; subst he; rw [hrn'] at hX; cases hX
        rw [occ_cons]
        simp only [hnX, ↓reduceIte]
        rw [← view_withPlain_other obs bound n X a (Ne.symm hnX)]; exact ih

/-- COMPLETENESS OF THE PROJECTION: when every repeated name's own fold succeeds, the flat
    level binds. -/
theorem flatBind_complete (obs : Nat → CountedResult × Option Algorithm) (repeated : List Ident)
    (family : Bool) :
    ∀ (pairs : List (Ident × Nat)) (bound : NeedBindState),
      (∀ X, repeated.contains X = true → ∃ g, gfold (view obs bound X) ((occ X pairs).map (contrib obs)) = .ok g) →
      ∃ env, flatBind obs repeated family bound pairs = .ok (some env)
  | [], bound, _ => ⟨bound, rfl⟩
  | (n, a) :: rest, bound, h => by
      have step : ∃ next, nameStep obs repeated family bound n a = .ok (some next) ∧
          ∀ X, repeated.contains X = true →
            ∃ g, gfold (view obs next X) ((occ X rest).map (contrib obs)) = .ok g := by
        by_cases hrn : repeated.contains n = true
        · obtain ⟨hok, -⟩ := nameStep_view obs repeated family bound n a hrn
          obtain ⟨g, hgn⟩ := h n hrn
          rw [occ_cons] at hgn
          simp only [↓reduceIte, List.map_cons, gfold] at hgn
          cases hg : gstep (view obs bound n) (contrib obs a) with
          | error c => rw [hg] at hgn; cases hgn
          | ok g' =>
            rw [hg] at hgn
            obtain ⟨next, hns, hv, hother⟩ := hok g' hg
            refine ⟨next, hns, ?_⟩
            intro X hX
            by_cases hnX : n = X
            · subst hnX; rw [hv]; exact ⟨g, hgn⟩
            · rw [hother X (Ne.symm hnX)]
              obtain ⟨gx, hgx⟩ := h X hX
              rw [occ_cons] at hgx
              simp only [hnX, ↓reduceIte] at hgx
              exact ⟨gx, hgx⟩
        · have hrn' : repeated.contains n = false := by simpa using hrn
          refine ⟨bound.withPlain n a, nameStep_plain_view obs repeated family bound n a hrn', ?_⟩
          intro X hX
          have hnX : n ≠ X := by intro he; subst he; rw [hrn'] at hX; cases hX
          rw [view_withPlain_other obs bound n X a (Ne.symm hnX)]
          obtain ⟨gx, hgx⟩ := h X hX
          rw [occ_cons] at hgx
          simp only [hnX, ↓reduceIte] at hgx
          exact ⟨gx, hgx⟩
      obtain ⟨next, hns, hrest⟩ := step
      obtain ⟨env, henv⟩ := flatBind_complete obs repeated family rest next hrest
      exact ⟨env, by simp [flatBind, hns, henv]⟩

/-! ### The production head -/

theorem flat_head_accepts (names : List Ident) :
    needAcceptsCardinality (names.map (fun n => NeedPattern.bind n)) names.length = true := by
  have hf : (names.map (fun n => NeedPattern.bind n)).filter NeedPattern.isCollecting = [] := by
    induction names with
    | nil => rfl
    | cons n ns ih => simp [NeedPattern.isCollecting, ih]
  simp [needAcceptsCardinality, needMinimumSuppliedSlots, hf]

theorem flat_head_sources (names : List Ident) (cells : List Nat) (hlen : cells.length = names.length) :
    needLevelSources (names.map (fun n => NeedPattern.bind n)) cells = cells.map NeedSource.cell := by
  apply need_level_sources_without_collector
  · induction names with
    | nil => rfl
    | cons n ns ih => simp [List.findIdx?_cons, NeedPattern.isCollecting]
  · simpa using hlen

theorem flat_head_shape (names : List Ident) (cells : List Nat) (hlen : cells.length = names.length) :
    names.map (fun n => NeedPattern.bind n) = namePatterns (names.zip cells) ∧
      cells.map NeedSource.cell = cellSources (names.zip cells) := by
  induction names generalizing cells with
  | nil => cases cells with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons n ns ih => cases cells with
    | nil => simp at hlen
    | cons c cs =>
      obtain ⟨h1, h2⟩ := ih cs (by simpa using hlen)
      exact ⟨by simp [namePatterns] at h1 ⊢; exact h1, by simp [cellSources] at h2 ⊢; exact h2⟩

/-- THE PRODUCTION BRIDGE: the generic core's `bindPatterns` (by definition the production
    `bindNeedPatterns` at `NeedChannels.capabilities`) over a flat head of name patterns and its
    stable supplied cells returns exactly `flatBind` over the written (name, cell) pairs,
    projected to its representatives. -/
theorem production_flat_head_is_flatBind (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (names : List Ident) (cells : List Nat)
    (hk : Stable k Inv obs cells) (hlen : cells.length = names.length) (family : Bool)
    (s : EvalState) (hs : Inv s) :
    ∃ t, Inv t ∧ runEval (NeedBinder.bindPatterns k (names.map (fun n => NeedPattern.bind n)) cells family) s
      = (.ofExcept ((flatBind obs (needRepeatedNames (names.map (fun n => NeedPattern.bind n))) family {}
          (names.zip cells)).map (Option.map NeedBindState.bound)), t) := by
  obtain ⟨hps, hsrc⟩ := flat_head_shape names cells hlen
  have hacc := flat_head_accepts names
  rw [← hlen] at hacc
  obtain ⟨t, it, ht⟩ := flat_level_is_flatBind k Inv obs cells hk
    (needRepeatedNames (names.map (fun n => NeedPattern.bind n))) family (names.zip cells) {} s
    (fun p hp => (List.of_mem_zip hp).2) hs
  refine ⟨t, it, ?_⟩
  simp only [NeedBinder.bindPatterns, NeedBinder.bindLevel, NeedBinder.cardinalityGate, hacc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, flat_head_sources names cells hlen, hsrc, runEval_bind]
  conv => enter [1, 1, 1, 2]; rw [hps]
  rw [ht]
  cases flatBind obs (needRepeatedNames (names.map (fun n => NeedPattern.bind n))) family {} (names.zip cells) <;>
    rfl

/-- THE PRODUCTION BINDING OF A FLAT HEAD IS EACH NAME'S `gfold`: when the production binding
    succeeds, each repeated name is bound to the representative `gfold` keeps over that name's own
    supplied contributions in written order — so results 1–4 describe the production binding. -/
theorem production_flat_binding_is_gfold (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (names : List Ident) (cells : List Nat)
    (hk : Stable k Inv obs cells) (hlen : cells.length = names.length) (family : Bool)
    (s t : EvalState) (hs : Inv s) (env : NeedEnv)
    (hrun : runEval (NeedBinder.bindPatterns k (names.map (fun n => NeedPattern.bind n)) cells family) s
      = (.ok (some env), t))
    (X : Ident) (hX : (needRepeatedNames (names.map (fun n => NeedPattern.bind n))).contains X = true) :
    ∃ g, gfold {} ((occ X (names.zip cells)).map (contrib obs)) = .ok g ∧
      (lookupAssoc X env).map (contrib obs) = g.rep := by
  obtain ⟨t', -, h⟩ := production_flat_head_is_flatBind k Inv obs names cells hk hlen family s hs
  rw [hrun] at h
  have hfb := congrArg Prod.fst h
  simp only at hfb
  cases hf : flatBind obs (needRepeatedNames (names.map (fun n => NeedPattern.bind n))) family {} (names.zip cells) with
  | error e => rw [hf] at hfb; cases hfb
  | ok o =>
    cases o with
    | none => rw [hf] at hfb; cases hfb
    | some st =>
      rw [hf] at hfb
      simp only [Except.map, EvalOutcome.ofExcept_ok, Option.map_some, EvalOutcome.ok.injEq,
        Option.some.injEq] at hfb
      have hp := flatBind_per_name obs _ family (names.zip cells) {} st hf X hX
      rw [view_empty] at hp
      refine ⟨view obs st X, hp, ?_⟩
      have henv : env = st.bound := by simpa [Except.map] using hfb
      subst henv
      rfl

/-- SATISFIABILITY, PRODUCTION: the production binding of a flat head with stable cells succeeds
    exactly when every repeated name's own fold succeeds. -/
theorem production_flat_binding_succeeds_iff (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (names : List Ident) (cells : List Nat)
    (hk : Stable k Inv obs cells) (hlen : cells.length = names.length) (family : Bool)
    (s : EvalState) (hs : Inv s) :
    (∃ env t, runEval (NeedBinder.bindPatterns k (names.map (fun n => NeedPattern.bind n)) cells family) s
      = (.ok (some env), t)) ↔
    ∀ X, (needRepeatedNames (names.map (fun n => NeedPattern.bind n))).contains X = true →
      ∃ g, gfold {} ((occ X (names.zip cells)).map (contrib obs)) = .ok g := by
  obtain ⟨t', -, h⟩ := production_flat_head_is_flatBind k Inv obs names cells hk hlen family s hs
  constructor
  · rintro ⟨env, t, hrun⟩ X hX
    obtain ⟨g, hg, -⟩ := production_flat_binding_is_gfold k Inv obs names cells hk hlen family s t hs env hrun X hX
    exact ⟨g, hg⟩
  · intro hall
    obtain ⟨env, henv⟩ := flatBind_complete obs (needRepeatedNames (names.map (fun n => NeedPattern.bind n)))
      family (names.zip cells) {} (by
        intro X hX
        obtain ⟨g, hg⟩ := hall X hX
        exact ⟨g, by rw [view_empty]; exact hg⟩)
    exact ⟨env.bound, t', by rw [h, henv]; rfl⟩

/-- THE PRODUCTION BINDING AGREES WITH THE DECLARATIVE PREDICATE: on stable cells, the production
    binding of a flat head succeeds exactly when every repeated name's contributions are a
    `GroupCompatible` (homogeneous) group, on the identity domain. -/
theorem production_flat_binding_succeeds_iff_compatible (k : NeedCapabilities EvalM) (Inv : EvalState → Prop)
    (obs : Nat → CountedResult × Option Algorithm) (names : List Ident) (cells : List Nat)
    (hk : Stable k Inv obs cells) (hlen : cells.length = names.length) (family : Bool)
    (s : EvalState) (hs : Inv s)
    (hT : ∀ X, CallableTransOn ((occ X (names.zip cells)).map (contrib obs))) :
    (∃ env t, runEval (NeedBinder.bindPatterns k (names.map (fun n => NeedPattern.bind n)) cells family) s
      = (.ok (some env), t)) ↔
    ∀ X, (needRepeatedNames (names.map (fun n => NeedPattern.bind n))).contains X = true →
      GroupCompatible ((occ X (names.zip cells)).map (contrib obs)) := by
  rw [production_flat_binding_succeeds_iff k Inv obs names cells hk hlen family s hs]
  exact forall_congr' fun X => imp_congr_right fun _ => gfold_ok_iff_compatible _ (hT X)

/-! ### A production instance of the VALUE half of stability -/

/-- Cells whose VALUE is already COMPLETED with the fixed observation. -/
def CompletedWith (obs : Nat → CountedResult × Option Algorithm) (cells : List Nat) (s : EvalState) : Prop :=
  ∀ a ∈ cells, ∃ cell, s.needs[a]? = some cell ∧ cell.state = .completed (.ok (obs a).1)

/-- The total public VALUE channel `demandNeed` is stable on completed cells: it returns the
    memoized counted value and leaves the state unchanged (`NeedControl.completed_reuse`). The
    CALLABLE half is stable on completed and Ready cells for the binder channels the evaluator
    passes (`NeedChannels.shell`; `NestedRepeatedNames.shell_model_caps`). -/
theorem demand_need_stable_on_completed (obs : Nat → CountedResult × Option Algorithm) (cells : List Nat)
    (a : Nat) (ha : a ∈ cells) (s : EvalState) (hs : CompletedWith obs cells s) :
    ∃ t, runEval (demandNeed a) s = (.ok (obs a).1, t) ∧ CompletedWith obs cells t := by
  obtain ⟨cell, hc, hst⟩ := hs a ha
  exact ⟨s, KatLang.NeedControl.Production.completed_reuse a s cell (.ok (obs a).1) hc hst, hs⟩

end KatLang.RepeatedNameLaws
