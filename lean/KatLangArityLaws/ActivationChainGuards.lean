import KatLangArityLaws.BreakpointReplay

open KatLang KatLang.EvaluatorCore KatLang.BreakpointReplay

/-!
# Activation chains: a real nested chase over three activated levels (ledger E-37, December 2026)

`production_chase_association` and `production_chase_repeat` (module `ActivationChainRest`) speak of every
`resolveAliasChase` request a public run observes. This module checks that the actual run of a host-parent
differential case reaches such a request with SEVERAL activated levels in the alias's declaring chain, so the
proved statements are not exercised only on single-level chases.

HP-31d (`dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialCorpus.cs`) reads the static
block member `S.A`, an alias of `H(z)`, under three activated levels `F(x)`, `G(y)` and `K(w)`, in eight
activations of `K`. Its chase of `A` starts at the unactivated level of `S`, so the nearest activation of the
alias's declaring chain is `K`'s, two activated levels sit above it, and the full chain and the nearest
activation are two representations of the same visit. The checks run the breakpoint replay of the public run
(`openRunStops`, which `BreakpointReplay.openRunStops_firstStop` identifies with the ordinary history's entries)
by compiled evaluation. The `#guard` checks supplement the kernel proofs in `ActivationChainRest`.
-/

namespace KatLang.ActivationChainGuards

/-- `LeanAstEncoder`'s encoding of HP-31d, copied from the generated `CoreTests/HostParentDifferential.lean`:

        F(x) = {
          G(y) = {
            K(w) = {
              H(z) = z + x + y + w
              S = {
                A = H
              }
              S.A(1) + S.A(2)
            }
            K(1) + K(2)
          }
          G(1) + G(2)
        }
        F(10) + F(20)                                                                                -/
def hp31d : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "F" (alg ["x"] [] [{ (privateLocalProp "G" (.localCapturedAncestorParams ["x"]) (alg ["y"] [] [{ (privateLocalProp "K" (.localCapturedAncestorParams ["x", "y"]) (alg ["w"] [] [privateProp "S" (alg [] [] [{ (privateLocalProp "A" (.localCapturedAncestorParams ["w", "x", "y"]) (.alias none [] [] (.resolve "H"))) with requiredOwnerDepths := some [("w", some 1), ("x", some 3), ("y", some 2)] }] []), { (privateLocalProp "H" (.localCapturedAncestorParams ["w", "x", "y"]) (alg ["z"] [] [] [(.binary .add (.binary .add (.binary .add (.param "z") (.param "x")) (.param "y")) (.param "w"))])) with requiredOwnerDepths := some [("w", some 0), ("x", some 2), ("y", some 1)] }] [(.binary .add (.dotCall (.resolve "S") "A" (some [.num 1])) (.dotCall (.resolve "S") "A" (some [.num 2])))])) with requiredOwnerDepths := some [("x", some 1), ("y", some 0)] }] [(.binary .add (.call (.resolve "K") [.num 1]) (.call (.resolve "K") [.num 2]))])) with requiredOwnerDepths := some [("x", some 0)] }] [(.binary .add (.call (.resolve "G") [.num 1]) (.call (.resolve "G") [.num 2]))])] [(.binary .add (.call (.resolve "F") [.num 10]) (.call (.resolve "F") [.num 20]))]))

/-- A chase request whose current algorithm's declaring chain satisfies `p`. -/
def chaseChain (p : List (Option Nat) → Bool) : EvalCall → EvalState → Bool
  | .resolveAliasChase _ _ a _ _ _, _ => p (ScopeCtx.activationChain a.parent)
  | _, _ => false

/-- Identify the actual alias by its own property and written target. The terminal algorithm of the
    same chase is also a chase input. Only the visit to `A` witnesses the three enclosing activations here. -/
def visitsNestedAlias : EvalCall → EvalState → Bool
  | .resolveAliasChase _ _ a@(.alias parent _ _ (.resolve "H") _ _) _ _ _, _ =>
      match ScopeCtx.activationChain parent with
      | none :: some k :: some g :: some f :: _ =>
          (aliasOwnProperty? a).map PropDef.name == some "A" &&
            nearestActivation? parent == some k && f < g && g < k
      | _ => false
  | _, _ => false

/-- The number of activated levels of a chain. -/
def activatedLevels (chain : List (Option Nat)) : Nat := (chain.filterMap id).length

/-- The activation indices of a chain, innermost first, strictly decrease outward. -/
def decreasingOutward : List Nat → Bool
  | a :: b :: rest => b < a && decreasingOutward (b :: rest)
  | _ => true

/-- A chase request one of whose activated levels is not older than every level inside it, or names an activation
    the entry state has not recorded. -/
def chaseOutOfOrder : EvalCall → EvalState → Bool
  | .resolveAliasChase _ _ a _ _ _, s =>
      let ids := (ScopeCtx.activationChain a.parent).filterMap id
      !decreasingOutward ids || ids.any (fun k => s.lexicalActivations.size ≤ k)
  | _, _ => false

-- The run is in the replay's observed domain.
#guard (openRunRoot? hp31d).isSome
-- It requests the chase of `S.A`: an unactivated level directly under three activated ones, …
#guard openRunStops hp31d visitsNestedAlias == some true
#guard openRunStops hp31d (chaseChain (fun c => activatedLevels c == 3)) == some true
-- … and no chase under more than three.
#guard openRunStops hp31d (chaseChain (fun c => 3 < activatedLevels c)) == some false
-- Every activated level of every requested chase was recorded before the request and is older than every
-- activated level inside it: activation identities are fresh, and an outer chain is fixed before its level.
#guard openRunStops hp31d chaseOutOfOrder == some false

end KatLang.ActivationChainGuards
