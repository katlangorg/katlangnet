import KatLang

open KatLang

/-!
# An `open` target head's duplicate pre-check is the `.resolve` arm's own check (December 2026)

The duplicate refusal of the structural parent search (`parentPropertyDuplicate?`, owner decision
2026-12-05) refuses an `open` target whose name head's nearest declaring level declares that name
more than once. The two engines ask it in different places:

* Lean asks it BEFORE the target's path: `resolveOpen` first matches `openTargetHeadDuplicate? e ctx`,
  and only on `none` runs `resolveAlgForOpen e ctx`. It was placed there while `resolveAlgForOpen` was
  the frozen E-30 layer's subject (`resolveAlgForOpen_eq_legacy`, `MemberAdmissionSites.lean`, now stated over
  the frozen copy `historicalResolveAlgForOpen` of `OpenStepDuplicateRefusal.lean`); the `.resolve` arm is unchanged.
* C# asks it INSIDE the `.Resolve` arm of `Evaluator.ResolveAlgForOpen`: after the direct lookup
  found the head (`LookupInParentsDirect`, whose `duplicated` verdict it reads) and before the
  builtin refusal.

`resolveAlgForOpenArmChecked` below is `resolveAlgForOpen` with the refusal moved into its `.resolve`
arm in the C# position; every other arm is verbatim. `resolveOpenArmChecked` is `resolveOpen` over it,
without the pre-check. RESULT: the two placements are ONE function — `resolveOpen_eq_armChecked`:
outcome, error payload, exit state and the reported target admissions, for every target expression
and context.

THE PREMISES, each proved here rather than assumed:
1. The head is the path's FIRST step. `Expr.openTargetHead` descends exactly the argumentless member
   steps `.dotMember o _ _ none`, and that arm of `resolveAlgForOpen` resolves its receiver `o` before
   anything else, in the same context. Every other form is its own head, and only a `.resolve` head can
   be refused (`openTargetHeadDuplicate?_dotMember`, `openTargetHeadDuplicate?_resolve`).
2. A refused step ends the path: `EvalM`'s bind returns an error without running its continuation
   (`error_bind`), so no later step, no `openStructure` walk and no admission runs.
3. A refusal implies a FOUND head. The verdict (`parentPropertyDuplicate?`) and the lookup
   (`lookupInParentsDirect`) read the ONE walk `parentProperty?` from the same scope,
   `scopeInContext a ctx` for the call stack's head `a` (`lookup_found_of_duplicate`). So the pre-check
   never refuses a head the arm reports as `unknownName`, nor a head under an empty call stack.
4. The refusal comes before the builtin refusal, as in C#. A head declared twice whose first
   declaration is a builtin reports `duplicateProperty`; the arm without the check reports
   `illegalInOpen` for it (guards below). Placed after the builtin refusal, the check would not give
   this function.

Lemmas `armChecked_of_none` and `armChecked_of_some` give the variant's path: `resolveAlgForOpen`'s own
when the pre-check finds nothing, the refusal itself when it refuses.

The theorem compares two Lean computations. Source inspection places C#'s duplicate check in the same
position within its name arm, and host-parent cases HP-33b, HP-33e and the dotted HP-33f exercise that
order. The static reference head inside `openStructure` has its own lookup, judged from the reference's own level;
its agreement with C#'s one-walk check is `openStructure_eq_noting` (`OpenStructureHeadCheck.lean`). HP-33c and the pre-wired
host cases HP-33l, HP-33m and HP-33o compare that path across the engines.
-/

namespace KatLang.OpenTargetHeadPrecheck

/-- `resolveAlgForOpen` with the head's duplicate refusal asked INSIDE its `.resolve` arm, where C# asks
    it (`Evaluator.ResolveAlgForOpen`'s `.Resolve` arm): after the direct lookup found the head and
    before the builtin refusal. Every other arm is `resolveAlgForOpen`'s, verbatim. -/
def resolveAlgForOpenArmChecked (e : Expr) (ctx : EvalCtx) : EvalM (Algorithm × List OpenAdmission) := do
  match e with
  | .algorithmExpr a => pure (wireOpenBlockToGlobalScope ctx a, [])
  | .capture _ => throw (Error.badOpenForm "captured value groups cannot be opened")
  | .resolve n =>
    match ctx.callStack with
    | a::_ =>
      match lookupInParentsDirect (scopeInContext a ctx) n with
      | some r =>
          match parentPropertyDuplicate? (scopeInContext a ctx) n with
          | some refusal => .error refusal
          | none =>
            if r.isBuiltin then .error (Error.illegalInOpen s!"builtin '{n}'")
            else pure (r, [])
      | none => .error (Error.unknownName n)
    | [] => .error (Error.unknownName n)
  | .dotMember o n _ none => do
    let (receiver, path) <- resolveAlgForOpenArmChecked o ctx
    let (a, crossed) <- openStructure (openStructureFuel receiver) ctx receiver
    match Algorithm.lookupPropDefAny? a n with
    | some p =>
        match memberDuplicate? a n with
        | some duplicate => .error duplicate
        | none =>
        if p.alg.isBuiltin then
          .error (Error.illegalInOpen s!"builtin not allowed in open: {openExprName o}.{n}")
        else if !p.isPublic then
          .error (Error.notPublicProperty (openExprName o) n)
        else match admitMember? ctx a p with
        | none => .error (Error.localOnlyProperty (openExprName o) n p.exposure)
        | some reads =>
          match Algorithm.lookupPublicProp a n with
          | some publicAlg => pure (childOfInContext a publicAlg ctx,
              path ++ crossed ++ openAdmissionOf reads (Error.localOnlyProperty (openExprName o) n p.exposure))
          | none   => .error (Error.notPublicProperty (openExprName o) n)
    | none =>
        if Algorithm.conditionalBranchesDefineProperty a n then
          .error (Error.localOnlyProperty (openExprName o) n .localConditional)
        else
          .error (Error.unknownProperty (openExprName o) n)
  | _ =>
      throw (Error.badOpenForm s!"{Expr.kind e}: {openExprName e}")

/-- `resolveOpen` over `resolveAlgForOpenArmChecked`, WITHOUT the pre-check: the C# placement. -/
def resolveOpenArmChecked (e : Expr) (ctx : EvalCtx) : EvalM (Algorithm × List OpenAdmission) := do
  let (target, path) <- resolveAlgForOpenArmChecked e ctx
  let (provider, crossed) <- openStructure (openStructureFuel target) ctx target
  if provider.isBuiltin then
    .error (Error.illegalInOpen s!"builtin '{openExprName e}'")
  else if provider.requiresArguments then
    .error (Error.illegalInOpen (openTargetRequiresArgumentsMessage (openExprName e) provider))
  else
    pure (provider, path ++ crossed)

/-! ## The premises -/

/-- Premise 2: `EvalM`'s bind returns an error without running its continuation. -/
theorem error_bind {α β : Type} (err : Error) (f : α → EvalM β) :
    ((EvalM.error err : EvalM α) >>= f) = EvalM.error err := rfl

/-- Premise 1: an argumentless member step's head is its receiver's, in the same context. -/
theorem openTargetHeadDuplicate?_dotMember (o : Expr) (n : Ident) (fb : Expr) (ctx : EvalCtx) :
    openTargetHeadDuplicate? (.dotMember o n fb none) ctx = openTargetHeadDuplicate? o ctx := rfl

/-- Premise 1: a name head is judged from the call stack's head, in context; nothing is refused under an
    empty call stack. -/
theorem openTargetHeadDuplicate?_resolve (n : Ident) (ctx : EvalCtx) :
    openTargetHeadDuplicate? (.resolve n) ctx =
      match ctx.callStack with
      | a :: _ => parentPropertyDuplicate? (scopeInContext a ctx) n
      | [] => none := by
  unfold openTargetHeadDuplicate?
  cases ctx.callStack <;> rfl

/-- Premise 3: the verdict and the direct lookup read the one walk `parentProperty?`, so a refused name
    is a found one. -/
theorem lookup_found_of_duplicate {sc : ScopeCtx} {n : Ident} {refusal : Error}
    (h : parentPropertyDuplicate? sc n = some refusal) : ∃ r, lookupInParentsDirect sc n = some r := by
  unfold parentPropertyDuplicate? at h
  unfold lookupInParentsDirect
  cases hp : parentProperty? sc n with
  | none => rw [hp] at h; cases h
  | some found => exact ⟨_, rfl⟩

/-! ## The variant's path -/

/-- Where the pre-check refuses nothing, the variant's path is `resolveAlgForOpen`'s. -/
theorem armChecked_of_none (e : Expr) (ctx : EvalCtx) (h : openTargetHeadDuplicate? e ctx = none) :
    resolveAlgForOpenArmChecked e ctx = resolveAlgForOpen e ctx := by
  cases e with
  | resolve n =>
    rw [openTargetHeadDuplicate?_resolve] at h
    simp only [resolveAlgForOpenArmChecked, resolveAlgForOpen]
    cases hs : ctx.callStack with
    | nil => rfl
    | cons a rest =>
      rw [hs] at h
      dsimp only at h ⊢
      cases lookupInParentsDirect (scopeInContext a ctx) n with
      | none => rfl
      | some r => dsimp only; rw [h]
  | dotMember o n fb args =>
    cases args with
    | some args => rfl
    | none =>
      rw [openTargetHeadDuplicate?_dotMember] at h
      have ih := armChecked_of_none o ctx h
      simp only [resolveAlgForOpenArmChecked, resolveAlgForOpen]
      rw [ih]
      rfl
  | _ => rfl

/-- Where the pre-check refuses, the variant's path reports that refusal itself. -/
theorem armChecked_of_some (e : Expr) (ctx : EvalCtx) (refusal : Error)
    (h : openTargetHeadDuplicate? e ctx = some refusal) :
    resolveAlgForOpenArmChecked e ctx = .error refusal := by
  cases e with
  | resolve n =>
    rw [openTargetHeadDuplicate?_resolve] at h
    cases hs : ctx.callStack with
    | nil => rw [hs] at h; cases h
    | cons a rest =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨r, hr⟩ := lookup_found_of_duplicate h
      simp only [resolveAlgForOpenArmChecked, hs, hr, h]
  | dotMember o n fb args =>
    cases args with
    | some args => cases h
    | none =>
      rw [openTargetHeadDuplicate?_dotMember] at h
      have ih := armChecked_of_some o ctx refusal h
      simp only [resolveAlgForOpenArmChecked]
      rw [ih]
      rfl
  | _ => cases h

/-! ## The result -/

/-- **The pre-check is the `.resolve` arm's own check.** `resolveOpen`, which asks
    `openTargetHeadDuplicate?` before the path, equals the variant that asks the same verdict inside the
    `.resolve` arm after a successful lookup and before the builtin refusal (C#'s placement): outcome,
    error payload, exit state and the reported target admissions, for every target and context. -/
theorem resolveOpen_eq_armChecked (e : Expr) (ctx : EvalCtx) :
    resolveOpen e ctx = resolveOpenArmChecked e ctx := by
  unfold resolveOpen resolveOpenArmChecked
  cases h : openTargetHeadDuplicate? e ctx with
  | some refusal =>
    dsimp only
    rw [armChecked_of_some e ctx refusal h]
    rfl
  | none =>
    dsimp only
    rw [armChecked_of_none e ctx h]

/-! ## Guards: the order against the builtin refusal (premise 4) -/

/-- A host level declaring `B` twice, the builtin `count` first and an ordinary algorithm second, and `C`
    once, a builtin; the context of a head algorithm under it. -/
def twice : ScopeCtx :=
  .mk none [] [] [{ name := "B", alg := .builtin .countBuiltin, isPublic := false }, { name := "B", alg := alg [] [] [] [.num 2], isPublic := false },
    { name := "C", alg := .builtin .countBuiltin, isPublic := false }] [] [] none (some (.host 1))

def underTwice : EvalCtx := EvalCtx.empty.push (Algorithm.mk (some twice) [] [] [] [.num 0])

/-- The outcome is the duplicate refusal of `name`. (`Error` has no `BEq`.) -/
def refusesDuplicate (name : Ident) : Except Error (Algorithm × List OpenAdmission) → Bool
  | .error (.duplicateProperty n) => n == name
  | _ => false

/-- The outcome is the builtin refusal. -/
def refusesBuiltin : Except Error (Algorithm × List OpenAdmission) → Bool
  | .error (.illegalInOpen _) => true
  | _ => false

/- The duplicated builtin head is the duplicate refusal in both placements, plain and dotted. -/
#guard refusesDuplicate "B" (runEvalM (resolveOpen (.resolve "B") underTwice))
#guard refusesDuplicate "B" (runEvalM (resolveOpenArmChecked (.resolve "B") underTwice))
#guard refusesDuplicate "B" (runEvalM (resolveOpen (.dotMember (.resolve "B") "X" (.resolve "X") none) underTwice))
#guard refusesDuplicate "B" (runEvalM (resolveOpenArmChecked (.dotMember (.resolve "B") "X" (.resolve "X") none) underTwice))
/- Without the check the arm selects the first `B`, the builtin, and refuses THAT: so the check must come
   before the builtin refusal for the two placements to agree. -/
#guard refusesBuiltin (runEvalM (resolveAlgForOpen (.resolve "B") underTwice))
/- A unique builtin head is the builtin refusal in both placements. -/
#guard refusesBuiltin (runEvalM (resolveOpen (.resolve "C") underTwice))
#guard refusesBuiltin (runEvalM (resolveOpenArmChecked (.resolve "C") underTwice))

end KatLang.OpenTargetHeadPrecheck
