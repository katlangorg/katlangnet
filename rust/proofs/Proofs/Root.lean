import Proofs.Output

/-! Both public observations enter the same wired root and use its one row. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

def entry : EvalCtx := { callStack := [preludeAlg] }

def owner (ps : List PropDef) (row : Expr) : Algorithm :=
  wireToCaller entry (block ps row)

def site (ps : List PropDef) (row : Expr) : EvalCtx := entry.push (owner ps row)

variable {e row : Expr} {ps : List PropDef} {s : EvalState} {err : Error}

theorem entered (exported : ps.all (fun p => p.exposure.isExported) = true) (row : Expr) :
    (enterAlgorithmBody (owner ps row) entry []).runState .empty =
      (.ok (site ps row),.empty) := by
  have admission : (!entry.enteringInvocation && (owner ps row).params.isEmpty &&
      (owner ps row).props.all (fun p => p.exposure.isExported)) = true := by
    exact exported
  rw [enterAlgorithmBody,ite_eq_left admission]
  rfl

theorem accepted (ps : List PropDef) (row : Expr) :
    (wireToCaller entry (block ps row)).acceptsZeroSuppliedArguments = true := by rfl

theorem public_ok (admitted : Admitted e (block ps row)) (ordinary : Ordinary row)
    (exported : ps.all (fun p => p.exposure.isExported) = true) (v : evaluation.Value)
    (h : (evalCounted row (site ps row) []).runState .empty = (.ok (counted (value v)),s)) :
    (runResultM e [[]]).runState .empty = (.ok (value v),s) ∧
      (countedRoot e).runState .empty = (.ok (value v,1),s) := by
  have hr : (evalZeroArgumentDemandOutputCounted (owner ps row) entry []).runState .empty =
      (.ok (value v,1),s) := by
    apply production_ok (.evalZeroArgumentDemandOutputCounted (owner ps row) entry [])
    exact body_ok (parent := some (scopeInContext preludeAlg entry)) (qs := [])
      (id := some (.syntax 0)) (props := ps) (entered exported row) ordinary h
  have hv : (evalRunValue (.algorithmExpr (block ps row)) entry []).runState .empty =
      (.ok (value v),s) := by
    apply production_ok (.evalRunValue (.algorithmExpr (block ps row)) entry [])
    change (evalZeroArgumentDemandOutputCounted (owner ps row) entry [] >>=
      fun out => pure out.fst).runState .empty = _
    rw [bind_value hr]
    rfl
  constructor
  · rw [runResultM,admission admitted]
    change (evalRunValue (.algorithmExpr (block ps row)) entry [] >>= exportRunValue).runState .empty = _
    rw [bind_value hv,export_ok]
    rfl
  · rw [countedRoot,LanguageSpecCases.runCountedM,admission admitted]
    change (evalZeroArgumentDemandOutputCounted (owner ps row) entry [] >>=
      fun pair => exportRunValue pair.1 >>= fun _ => pure pair).runState .empty = _
    rw [bind_value hr,export_ok]
    rfl

theorem public_error (admitted : Admitted e (block ps row))
    (exported : ps.all (fun p => p.exposure.isExported) = true)
    (h : (evalCounted row (site ps row) []).runState .empty = (.error err,s)) :
    (runResultM e [[]]).runState .empty = (.error err.nestMissingOutput,s) ∧
      (countedRoot e).runState .empty = (.error err.nestMissingOutput,s) := by
  have hr : (evalZeroArgumentDemandOutputCounted (owner ps row) entry []).runState .empty =
      (.error err.nestMissingOutput,s) := by
    apply production_error (.evalZeroArgumentDemandOutputCounted (owner ps row) entry [])
    exact body_error (parent := some (scopeInContext preludeAlg entry)) (qs := [])
      (id := some (.syntax 0)) (props := ps) (entered exported row) h
  have hv : (evalRunValue (.algorithmExpr (block ps row)) entry []).runState .empty =
      (.error err.nestMissingOutput,s) := by
    apply production_error (.evalRunValue (.algorithmExpr (block ps row)) entry [])
    exact bind_failure hr (fun out => pure out.fst)
  constructor
  · rw [runResultM,admission admitted]
    exact bind_failure hv exportRunValue
  · rw [countedRoot,LanguageSpecCases.runCountedM,admission admitted]
    exact bind_failure hr (fun pair => exportRunValue pair.1 >>= fun _ => pure pair)

def literalItem : syntax.Literal → evaluation.Item
  | .Boolean b => .Boolean b
  | .Empty => .EmptySequence

theorem literal_value (l : syntax.Literal) :
    evaluation.literal l = .ok (literalItem l) := by cases l <;> rfl

theorem literal_count (l : syntax.Literal) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalCounted (atomExpr l) ctx env).runState s =
      (.ok (counted (item (literalItem l))),s) := by
  cases l <;> exact atom_counted _ _ _ _

def fresh : evaluation.State := ⟨none,Aeneas.Std.alloc.vec.Vec.new _⟩

theorem literal_execution (t : Text) (l : syntax.Literal) :
    ∃ r, evaluation.execute (.Literal l) = .ok (.Ok r) ∧ Live t (.Literal l) r := by
  let v := evaluation.Value.Single (literalItem l)
  have both := public_ok (literal_admitted (atom_ground l)) (atom_ordinary l) rfl v
    (literal_count l _ _ _)
  let r : evaluation.Report := ⟨none,fresh,.Value v 1#usize⟩
  refine ⟨r,by simp [evaluation.execute,evaluation.State.empty,literal_value,r,v,fresh],trivial,
    .empty,rfl,rfl,rfl,?_,?_⟩
  · exact ⟨new_val _,by simp,rfl⟩
  · exact ⟨by simp,both⟩

end Execution
end RustM2
