import Proofs.M4.Incoming

/-! States that the public encoder excludes. These are closed terms of
the semantic dependency, without a platform-specific error constructor. -/

namespace RustM4.Host.Witness

open KatLang

def held (token : Option PropertyIdentity) (args : List Ident)
    (activation : Option Nat := none) : Expr :=
  .algorithmExpr (.mk (some (.mk none args [] [] [] [] activation token)) [] [] [] [.num 1])

def double (a b : Nat) (args : List Ident) : Expr :=
  .listLiteral [held (some (.host a)) [], held (some (.host b)) args]

theorem lost : checkIncomingProgram (held (some (.host 4)) [] (some 3)) =
    .error .hostMisplaced := by
  simp [held,checkIncomingProgram,Expr.holdsActivatedHostLevel,Algorithm.holdsActivatedHostLevel,
    ScopeCtx.parentHoldsActivatedHostLevel,PropertyIdentity.hostToken?]

theorem unmarked : checkIncomingProgram (held none [] (some 3)) = .ok () := by
  simp [held,checkIncomingProgram,Expr.holdsActivatedHostLevel,Algorithm.holdsActivatedHostLevel,
    ScopeCtx.parentHoldsActivatedHostLevel,PropertyIdentity.hostToken?]
  rfl

/- The description of a host level contains reprStr of its members
and its parent chain. Run these finite observations against the actual
printer. These guards contribute no equality lemma to another proof. -/
#guard match checkIncomingProgram
    ((identifyPropertyExpr (held (some (.host 4)) [] (some 3))).run' 0) with
  | .ok () => true
  | _ => false
#guard match hostTokenViolation? (double 17 17 ["x"]) with
  | some (.hostIncoherent 17) => true
  | _ => false
#guard (hostTokenViolation? (double 17 18 ["x"])).isNone
#guard (hostTokenViolation? (double 17 17 [])).isNone
#guard match hostTokenViolation? (.listLiteral
      [double 17 17 ["x"],held (some (.host 4)) [] (some 3)]) with
  | some .hostMisplaced => true
  | _ => false

/- The canonical declaration comparison uses the printer for target
views, parameter lists and clause heads. Keep both equality and conflict
controls for each path. None proves the universal Printed premise. -/
private def user (id : Nat) (truth : Bool) (ps : List ParameterPattern := []) : Algorithm :=
  .mk none ps [] [] [.boolLiteral truth] (some (.shared id))

private def family (n : Int) : Algorithm :=
  .conditional none [] [⟨.litInt n,user 15 true⟩] (some (.shared 14))

private def difference (a b : Algorithm) : Option DeclarationField :=
  declarationConflict? (.listLiteral [.algorithmExpr a,.algorithmExpr b])

#guard (difference (user 14 true) (user 14 true)).isNone
#guard (difference (user 14 true) (user 15 false)).isNone
#guard match difference (user 14 true) (user 14 false) with
  | some .output => true
  | _ => false
#guard (difference (user 14 true [.capture ⟨"x",.normal⟩])
    (user 14 true [.capture ⟨"x",.normal⟩])).isNone
#guard match difference (user 14 true [.capture ⟨"x",.normal⟩])
    (user 14 true [.capture ⟨"y",.normal⟩]) with
  | some .parameters => true
  | _ => false
#guard (difference (family 1) (family 1)).isNone
#guard match difference (family 1) (family 2) with
  | some .branches => true
  | _ => false

end RustM4.Host.Witness
