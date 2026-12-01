import KatLang

open KatLang

/-!
# Static input domain of navigation admissibility

The static selection model of exposure, its walks and its admission predicates — `paramsBound`,
`exposureFull`, `exposureComplete` and `exposureDeep` — are
defined in `lean/KatLang.lean` (§ Static exposure), in this namespace, beside THE EXPOSURE JUDGMENT
(`KatLang.deriveExposure`, Q-59), which derives a program's classification from them. This module
states the source domain over those predicates and proves its consequences; theorems carry the
predicates as hypotheses, and nothing here is evaluated by the evaluator. For the model's
assumptions, the domain of the fixtures, the census and the source-entry obligation, see
[ledger E-18.12](../../docs/design/formal-correspondence-ledger.md#e-1812-the-static-exposure-model-f1).
-/

namespace KatLang.NavigationSourceDomain

/-- **STATIC SOURCE DOMAIN**: bound parameters and static exposure. This is a premise of the existing proofs.
    The valid source `ExposureJudgmentGuards.inlineOpen` fails its exposure predicate.
    Model/evaluator agreement on the admitted domain and fuel sufficiency are argued (the section note of
    `lean/KatLang.lean` § Static exposure). -/
structure SourceDomain (program : Expr) : Prop where
  bound : paramsBound program = true
  exposed : exposureFull program = true

/-- The direct-lexical FRAGMENT of the source domain (the B2 preparation's `SourceLike`). -/
structure SourceLike (program : Expr) : Prop where
  bound : paramsBound program = true
  exposed : exposureComplete program = true

/-- The RESTRICTED domain: bound parameters and deep exposure. It excludes programs a source front
    end accepts (`NavigationSourceDomainGuards.OutsideContainer`). -/
structure DeepSourceLike (program : Expr) : Prop where
  bound : paramsBound program = true
  exposed : exposureDeep program = true

instance (program : Expr) : Decidable (SourceDomain program) :=
  if hb : paramsBound program = true then
    if he : exposureFull program = true then isTrue ⟨hb, he⟩
    else isFalse (fun h => he h.exposed)
  else isFalse (fun h => hb h.bound)

instance (program : Expr) : Decidable (SourceLike program) :=
  if hb : paramsBound program = true then
    if he : exposureComplete program = true then isTrue ⟨hb, he⟩
    else isFalse (fun h => he h.exposed)
  else isFalse (fun h => hb h.bound)

instance (program : Expr) : Decidable (DeepSourceLike program) :=
  if hb : paramsBound program = true then
    if he : exposureDeep program = true then isTrue ⟨hb, he⟩
    else isFalse (fun h => he h.exposed)
  else isFalse (fun h => hb h.bound)

/-! ## The parameter-row consequence -/

/-- What a parameter-row alias requires, in every mode: its row's parameter, at the NEAREST level
    of its declaring stack that binds it — unless the alias is a LOADED MODULE's root (excluded by
    `hroot`), whose chain is cut at its own level: no level of its holder binds its row. -/
theorem reqAlg_paramRow (mode : Mode) (stack : Stack) (self : Option Ident) (parent : Option ScopeCtx)
    (opens : List Expr) (props : List PropDef) (y : Ident) (id : Option PropertyIdentity) (reference : Bool)
    (hroot : (Algorithm.alias parent opens props (.param y) id reference).isModuleRoot = false)
    (k : Nat) (hk : ownerIndex? stack y = some k) :
    (y, k) ∈ reqAlg mode stack [] self (.alias parent opens props (.param y) id reference) := by
  have hown : ownerIndex? (levelOf (childKey stack self) self (.alias parent opens props (.param y) id reference) :: stack) y =
      some (k + 1) := by
    simp only [ownerIndex?, hk, Option.map_some]
    rfl
  simp only [reqAlg, collectAlg, hroot, Bool.false_eq_true, ite_false, collectExpr, Reqs.cat, escaping,
    List.nil_append, List.singleton_append, hown]
  simp

/-- **THE PARAMETER-ROW CONSEQUENCE OF EXPOSURE.** A member whose algorithm is a parameter-row alias
    that is no loaded module's root (`hroot`), and whose metadata passes `memberExposed` (any mode),
    declares its row's parameter at the nearest level of its declaring stack that binds it. -/
theorem declared_paramRow {mode : Mode} {stack : Stack} {p : PropDef} (h : memberExposed mode stack p = true)
    {parent : Option ScopeCtx} {opens : List Expr} {props : List PropDef} {y : Ident}
    {id : Option PropertyIdentity} {reference : Bool}
    (halg : p.alg = .alias parent opens props (.param y) id reference)
    (hroot : (Algorithm.alias parent opens props (.param y) id reference).isModuleRoot = false) {k : Nat}
    (hk : ownerIndex? stack y = some k) : (y, k) ∈ declared stack p := by
  unfold memberExposed at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2.1 (y, k) (by rw [halg]; exact reqAlg_paramRow mode stack _ _ _ _ y _ _ hroot k hk)
  exact List.elem_iff.mp (by simpa using hall)


end KatLang.NavigationSourceDomain
