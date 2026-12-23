import Proofs.AdmissionHead

/-! Identification assigns three distinct syntactic identities in the declaration case. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

def proc (qs : List ParameterPattern) (body : Expr) : Algorithm :=
  .mk none qs [] [] [body] (some (.syntax 2))

def member (n : String) (qs : List ParameterPattern) (body : Expr) : PropDef :=
  { privateProp n (proc qs body) with identity := some (.syntax 1) }

def block (ps : List PropDef) (row : Expr) : Algorithm :=
  .mk none [] [] ps [row] (some (.syntax 0))

def raw (n : String) (qs : List ParameterPattern) (body row : Expr) : Expr :=
  .algorithmExpr (.mk none [] [] [privateProp n (.mk none qs [] [] [body])] [row])

structure Admitted (e : Expr) (a : Algorithm) : Prop where
  clean : e.holdsActivatedHostLevel = false
  identify : (identifyPropertyExpr e).run' 0 = .algorithmExpr a
  admitted : checkProgramAdmission (.algorithmExpr a) = .ok ()

theorem admission {e a} (h : Admitted e a) {α : Type} (run : Expr → EvalM α) :
    withAdmittedProgram e run = run (.algorithmExpr a) := by
  rw [withAdmittedProgram,h.identify]
  simp only [validateIncomingProgram,checkIncomingProgram,h.clean,Bool.false_eq_true,
    ↓reduceIte,validateExplicitParamOutputInvariantExpr,h.admitted]
  rfl

variable {body row : Expr} {qs : List ParameterPattern} {n : String}

private theorem proc_valid (h : Ground body) (v : AdmittedHead qs)
    (n : Ident) (chain : List Algorithm) (fuel : Nat) :
    validateAlgorithmTree (proc qs body) n chain fuel = .ok () := by
  unfold proc
  rw [validateAlgorithmTree]
  simp [Algorithm.hasSingletonSequencePattern,Algorithm.hasMultipleCollectingCaptures,
    v.group,v.collector,v.repeated,v.noMeta,h.validate]

private theorem block_valid (h : Ground body) (v : AdmittedHead qs) (r : Ground row)
    (n : Ident) (fuel : Nat) :
    validateExprTree (.algorithmExpr (block [member n qs body] row)) [] fuel = .ok () := by
  unfold block
  rw [validateExprTree,validateAlgorithmTree]
  simp [Algorithm.hasSingletonSequencePattern,Algorithm.hasMultipleCollectingCaptures,
    empty_head.group,empty_head.collector,empty_head.repeated,empty_head.noMeta,
    member,privateProp,proc_valid h v,r.validate]
  rfl

private theorem identified (h : Ground body) (r : Ground row) (n : String) (qs : List ParameterPattern) :
    (identifyPropertyExpr (raw n qs body row)).run' 0 =
      .algorithmExpr (block [member n qs body] row) := by
  simp [raw,identifyPropertyExpr,identifyPropertyAlgorithm,identifyPropertyDefinition,
    privateProp,h.identify,r.identify]
  rfl

private theorem distinct (h : Ground body) (r : Ground row) (n : String) (qs : List ParameterPattern) :
    declarationOccurrencesExpr (.algorithmExpr (block [member n qs body] row)) =
      [⟨some (.syntax 0),some (block [member n qs body] row),[],[member n qs body]⟩,
       ⟨some (.syntax 2),some (proc qs body),[],[]⟩] := by
  simp [block,member,privateProp,proc,declarationOccurrencesExpr,
    declarationOccurrencesAlgorithm,h.declarations,r.declarations]

private theorem no_host (h : Ground body) (r : Ground row) (n : String) (qs : List ParameterPattern) :
    hostTokenViolation? (.algorithmExpr (block [member n qs body] row)) = none := by
  simp [hostTokenViolation?,block,member,privateProp,proc,scanHostProvenanceExpr,
    scanHostProvenanceAlgorithm,scanHostProvenanceProperty,Algorithm.declarationId,
    PropertyIdentity.hostToken?,h.scan,r.scan]
  rfl

theorem call_admitted (h : Ground body) (v : AdmittedHead qs) (r : Ground row) (n : String) :
    Admitted (raw n qs body row) (block [member n qs body] row) := by
  refine ⟨?_,identified h r n qs,?_⟩
  · simp [raw,privateProp,Expr.holdsActivatedHostLevel,Algorithm.holdsActivatedHostLevel,
      ScopeCtx.parentHoldsActivatedHostLevel,h.clean,r.clean]
  have conflict : declarationViolation? (.algorithmExpr (block [member n qs body] row)) = none := by
    rw [declarationViolation?,declarationConflict?,declarationDifferences,distinct h r]
    rfl
  have dup : duplicateNameViolation? (.algorithmExpr (block [member n qs body] row)) = none := by
    rw [duplicateNameViolation?,distinct h r]
    rfl
  rw [checkProgramAdmission,no_host h r,conflict,dup]
  exact block_valid h v r n _

theorem literal_admitted (r : Ground row) :
    Admitted (.algorithmExpr (alg [] [] [] [row])) (block [] row) := by
  constructor
  · simp [alg,Expr.holdsActivatedHostLevel,Algorithm.holdsActivatedHostLevel,
      ScopeCtx.parentHoldsActivatedHostLevel,r.clean]
  · simp [alg,identifyPropertyExpr,identifyPropertyAlgorithm,r.identify]
    rfl
  · have host : hostTokenViolation? (.algorithmExpr (block [] row)) = none := by
      simp [hostTokenViolation?,block,scanHostProvenanceExpr,scanHostProvenanceAlgorithm,
        Algorithm.declarationId,PropertyIdentity.hostToken?,r.scan]
      rfl
    have occ : declarationOccurrencesExpr (.algorithmExpr (block [] row)) =
        [⟨some (.syntax 0),some (block [] row),[],[]⟩] := by
      simp [block,declarationOccurrencesExpr,declarationOccurrencesAlgorithm,r.declarations]
    have conflict : declarationViolation? (.algorithmExpr (block [] row)) = none := by
      rw [declarationViolation?,declarationConflict?,declarationDifferences,occ]
      rfl
    have dup : duplicateNameViolation? (.algorithmExpr (block [] row)) = none := by
      rw [duplicateNameViolation?,occ]
      rfl
    have val (fuel) : validateExprTree (.algorithmExpr (block [] row)) [] fuel = .ok () := by
      unfold block
      rw [validateExprTree,validateAlgorithmTree]
      simp [Algorithm.hasSingletonSequencePattern,Algorithm.hasMultipleCollectingCaptures,
        empty_head.group,empty_head.collector,empty_head.repeated,empty_head.noMeta,r.validate]
    rw [checkProgramAdmission,host,conflict,dup]
    exact val _

end Execution
end RustM2
