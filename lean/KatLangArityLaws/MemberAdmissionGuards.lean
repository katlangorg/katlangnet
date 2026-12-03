import KatLangArityLaws.MemberAdmission

open KatLang KatLang.MemberAdmission

/-!
# THE member admission, executed

Concrete runs of `admitMember?` at the corners `MemberAdmission.lean` covers universally: the
evidence's shape (one serial per requirement, in requirement order, duplicates kept; empty for an
exported member and for explicitly empty positions), malformed host depths (a requirement without a
depth, a depth above the chain), a requirement naming a parameter its owner does not bind, a context
without a site scope, a DETACHED owner activation (and the watermark control), an unactivated owner,
and a synthetic context whose lexical chain holds the owner's declaration under ANOTHER activation.
Every input is also checked against the former gate guarding the former evidence (`agrees`), and a
refused access is shown to have had nonempty former evidence: the evidence is read only on success.
-/

namespace KatLang.MemberAdmissionGuards

/-- The owner level `Own(x, y)`, with a declaration identity. -/
def own : Algorithm := (alg ["x", "y"] [] [] [.param "x"]).withDeclarationId (some (.syntax 900))

/-- Another declaration: never `own`'s level. -/
def other : Algorithm := (alg ["x"] [] [] [.param "x"]).withDeclarationId (some (.syntax 901))

/-- A local-only member requiring `required`, with exact positions (`some`) or names only (`none`). -/
def member (required : List Ident) (depths : Option (List (Ident × Option Nat))) : PropDef :=
  { privateLocalProp "V" (.localCapturedAncestorParams required) (alg [] [] [] [.param "x"]) with
    requiredOwnerDepths := depths }

/-- An exported member. -/
def exported : PropDef := privateProp "E" (alg [] [] [] [.num 1])

/-- A site inside `own`'s activation `5`, under the watermark `detachedBefore` with the detached owners
    `detachedOwners`. -/
def site (detachedBefore : Nat := 0) (detachedOwners : List Nat := []) : EvalCtx :=
  { callStack := [], headScope := some (own.asScopeCtx.withActivation 5),
    detachedBefore := detachedBefore, detachedOwners := detachedOwners }

/-- A nested container whose parent is `own` under activation `7`. -/
def inner : Algorithm := (alg [] [] [] [.num 1]).withParent (some (own.asScopeCtx.withActivation 7))

/-- A site inside `own`'s activation `7`. -/
def site7 : EvalCtx := { callStack := [], headScope := some (own.asScopeCtx.withActivation 7) }

/-- The inner owner binds `x` at activation 7 and shadows the outer owner's `x` at activation 5. -/
def shadowingOwner : Algorithm := other.withParent (some (own.asScopeCtx.withActivation 5))

def shadowingSite : EvalCtx := { callStack := [], headScope := some (shadowingOwner.asScopeCtx.withActivation 7) }

/-- The admission and the former gate guarding the former evidence agree (`admitMember?_eq_legacy`). -/
def agrees (ctx : EvalCtx) (container : Algorithm) (p : PropDef) : Bool :=
  admitMember? ctx container p ==
    (if legacyMemberAccessible? ctx container p then some (legacyMemberAccessActivations ctx container p)
     else none)

/-! ## The evidence's shape -/

-- An exported member is admitted with no evidence.
#guard admitMember? (site) own exported == some []
-- One positioned requirement: the owner's activation.
#guard admitMember? (site) own (member ["x"] (some [("x", some 0)])) == some [5]
-- One serial per requirement, in requirement order, duplicates kept.
#guard admitMember? (site) own (member ["x", "y"] (some [("x", some 0), ("y", some 0), ("x", some 0)])) ==
  some [5, 5, 5]
-- Names only: the nearest owner of each required name, duplicates kept.
#guard admitMember? (site) own (member ["x", "y", "x"] none) == some [5, 5, 5]
-- Explicitly EMPTY positions require nothing, whatever the names say.
#guard admitMember? (site) own (member ["x"] (some [])) == some []
-- An owner one level up, under its own activation.
#guard admitMember? site7 inner (member ["x"] (some [("x", some 1)])) == some [7]
-- Exact depths can select either binding of x. The sequence distinguishes reversal, sorting and deduplication.
#guard admitMember? shadowingSite shadowingOwner
  (member ["x"] (some [("x", some 1), ("x", some 0), ("x", some 1), ("x", some 0)])) == some [5, 7, 5, 7]
-- Without depths, x uses the nearest owner and y uses the outer one.
#guard admitMember? shadowingSite shadowingOwner (member ["y", "x", "y", "x"] none) == some [5, 7, 5, 7]

/-! ## Refusals -/

-- Malformed host depths: a requirement without a depth, and a depth above the chain.
#guard admitMember? (site) own (member ["x"] (some [("x", none)])) == none
#guard admitMember? (site) own (member ["x"] (some [("x", some 3)])) == none
-- A positioned requirement whose owner does not bind the required name.
#guard admitMember? (site) own (member ["z"] (some [("z", some 0)])) == none
-- One failing requirement refuses the whole access, wherever it stands.
#guard admitMember? (site) own (member ["x", "z"] (some [("x", some 0), ("z", some 0)])) == none
#guard admitMember? (site) own (member ["z", "x"] (some [("z", some 0), ("x", some 0)])) == none
-- Names only: a required name no level binds.
#guard admitMember? (site) own (member ["z"] none) == none
-- No site scope.
#guard admitMember? { callStack := [] } own (member ["x"] (some [("x", some 0)])) == none
#guard admitMember? { callStack := [] } own (member ["x"] none) == none
-- A DETACHED owner activation, positioned and names only.
#guard admitMember? (site 6 [5]) own (member ["x"] (some [("x", some 0)])) == none
#guard admitMember? (site 6 [5]) own (member ["x"] none) == none
-- Controls: the watermark at the activation, or the activation no detached owner, detaches nothing.
#guard admitMember? (site 5 [5]) own (member ["x"] (some [("x", some 0)])) == some [5]
#guard admitMember? (site 6 [4]) own (member ["x"] (some [("x", some 0)])) == some [5]
-- An unactivated owner: the site is `own`'s level without an activation.
#guard admitMember? { callStack := [], headScope := some own.asScopeCtx } own (member ["x"] (some [("x", some 0)])) ==
  none
-- A synthetic context inconsistent with the container: the site is another declaration.
#guard admitMember? { callStack := [], headScope := some (other.asScopeCtx.withActivation 5) } own
  (member ["x"] (some [("x", some 0)])) == none
-- ... and one whose chain holds the owner's declaration under ANOTHER activation (`5`, not `7`).
#guard admitMember? (site) inner (member ["x"] (some [("x", some 1)])) == none
-- A branch-only member declared by a host.
#guard admitMember? (site) own { exported with exposure := .localConditional } == none

/-! ## The former definitions, on every input above -/

-- The former evidence of a refused access is NOT empty: the evidence is read only on success.
#guard legacyMemberAccessActivations (site 6 [5]) own (member ["x"] (some [("x", some 0)])) == [5]
#guard legacyMemberAccessActivations (site) inner (member ["x"] (some [("x", some 1)])) == [7]

#guard [ (site, own, exported),
         (site, own, member ["x"] (some [("x", some 0)])),
         (site, own, member ["x", "y"] (some [("x", some 0), ("y", some 0), ("x", some 0)])),
         (site, own, member ["x", "y", "x"] none),
         (site, own, member ["x"] (some [])),
         (site7, inner, member ["x"] (some [("x", some 1)])),
         (shadowingSite, shadowingOwner, member ["x"] (some [("x", some 1), ("x", some 0), ("x", some 1), ("x", some 0)])),
         (shadowingSite, shadowingOwner, member ["y", "x", "y", "x"] none),
         (site, own, member ["x"] (some [("x", none)])),
         (site, own, member ["x"] (some [("x", some 3)])),
         (site, own, member ["z"] (some [("z", some 0)])),
         (site, own, member ["x", "z"] (some [("x", some 0), ("z", some 0)])),
         (site, own, member ["z", "x"] (some [("z", some 0), ("x", some 0)])),
         (site, own, member ["z"] none),
         ({ callStack := [] }, own, member ["x"] (some [("x", some 0)])),
         ({ callStack := [] }, own, member ["x"] none),
         (site 6 [5], own, member ["x"] (some [("x", some 0)])),
         (site 6 [5], own, member ["x"] none),
         (site 5 [5], own, member ["x"] (some [("x", some 0)])),
         (site 6 [4], own, member ["x"] (some [("x", some 0)])),
         ({ callStack := [], headScope := some own.asScopeCtx }, own, member ["x"] (some [("x", some 0)])),
         ({ callStack := [], headScope := some (other.asScopeCtx.withActivation 5) }, own, member ["x"] (some [("x", some 0)])),
         (site, inner, member ["x"] (some [("x", some 1)])),
         (site, own, { exported with exposure := .localConditional }) ].all
  fun (ctx, container, p) => agrees ctx container p

end KatLang.MemberAdmissionGuards
