import Proofs.M4.CoreTree

/-! The canonical validation of a place is the rule of the place itself,
then the validation of what stands below it. -/

namespace RustM4.CoreTree

open KatLang

/-- The rules of one algorithm, apart from its parts. The chain is the one
around it and the number is the fuel of the alias chase. -/
def rules (n : Nat) (c : List Algorithm) (t : Ident) (a : Algorithm) : Core := do
  if a.hasSingletonSequencePattern then
    .error .singletonSequencePattern
  if a.hasMultipleCollectingCaptures then
    .error .multipleCollectingCaptures
  match a with
  | .mk _ ps _ _ out _ =>
      if let some .repeatedNameIncludesCollecting := ParameterPattern.signatureViolation? ps then
        .error .repeatedNameIncludesCollecting
      if (ParameterPattern.metaViolation? ps).isSome then
        .error .invalidMetaParameter
      if !ps.isEmpty && out.isEmpty then
        .error .explicitParamsRequireOutput
  | .builtin _ => pure ()
  | .conditional .. =>
      if a.hasFamilyDirectCollector then
        .error .familyDirectCollector
      if a.hasFamilyRepeatedNameIncludingCollecting then
        .error .repeatedNameIncludesCollecting
      validateConditionalBranchArities t a
  | .alias _ _ _ target _ _ =>
      if !(target.isStaticAliasPath || target.isRuntimeAliasRow) then
        .error (.aliasTargetNotStaticPath (openExprName target))
      if staticAliasCycle n c a then
        .error .aliasCycle

def own (n : Nat) (j : Job) : Core :=
  match j.item with
  | .body a => rules n (outer a j.chain) j.title a
  | _ => .ok ()

def check (n : Nat) (j : Job) : Core :=
  match j.item with
  | .expr e => validateExprTree e j.chain n
  | .rows es => each (fun e => validateExprTree e j.chain n) es
  | .body a => validateAlgorithmTree a j.title j.chain n
  | .level s => validateScopeTree s n
  | .leaf => .ok ()

theorem then_ok (x : Core) : (x >>= fun _ => (.ok () : Core)) = x := by
  cases x <;> rfl

theorem ok_then (x : Core) : ((.ok () : Core) >>= fun _ => x) = x := rfl

theorem attach_each (f : α → Core) (xs : List α) (g : {x // x ∈ xs} → Core)
    (h : ∀ x mem, g ⟨x,mem⟩ = f x) : xs.attach.forM g = each f xs := by
  rw [form_each]
  have := each_map f Subtype.val xs.attach
  rw [List.attach_map_subtype_val] at this
  rw [this]
  congr 1
  funext x
  exact h x.1 x.2

theorem check_rows (n : Nat) (es : List Expr) (c : List Algorithm) (t : Ident) :
    each (fun e => validateExprTree e c n) es = check n ⟨.rows es,c,t⟩ := rfl

theorem check_expr (n : Nat) (e : Expr) (c : List Algorithm) (t : Ident) :
    check n ⟨.expr e,c,t⟩ = each (check n) (below ⟨.expr e,c,t⟩) := by
  have rows (es : List Expr) (f : {x // x ∈ es} → Core)
      (h : ∀ x mem, f ⟨x,mem⟩ = validateExprTree x c n) :
      es.attach.forM f = check n ⟨.rows es,c,plain⟩ := attach_each _ es f h
  change validateExprTree e c n = _
  rw [validateExprTree.eq_def]
  cases e with
  | param | num | stringLiteral | boolLiteral | resolve | emptySequence => rfl
  | unary o e | sequenceSpread e => exact (each_one (check n) ⟨.expr e,c,plain⟩).symm
  | algorithmExpr a => exact (each_one (check n) ⟨.body a,c,plain⟩).symm
  | binary o a b =>
    simp only [below,terms,List.map_cons,List.map_nil,each,then_ok]
    rfl
  | comparison e ls =>
    simp only [below,terms,List.map_cons,List.map_map,each]
    refine congrArg _ (funext fun _ => ?_)
    rw [attach_each (fun l => validateExprTree l.operand c n) ls _ (fun _ _ => rfl),each_map]
    rfl
  | index e es | call e es =>
    simp only [below,terms,List.map_cons,List.map_nil,each,then_ok]
    refine congrArg _ (funext fun _ => ?_)
    exact rows es _ fun _ _ => rfl
  | listLiteral es | capture es =>
    simp only [below,terms,List.map_cons,List.map_nil,each,then_ok]
    exact rows es _ fun _ _ => rfl
  | dotMember e m f args =>
    cases args with
    | none =>
      simp only [below,terms,List.map_cons,List.map_nil,Option.toList_none,each]
      rfl
    | some es =>
      simp only [below,terms,List.map_cons,List.map_nil,Option.toList_some,each,then_ok]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
      exact rows es _ fun _ _ => rfl

theorem check_members (n : Nat) (c : List Algorithm) (ps : List PropDef) :
    each (check n) (members c ps) = each (fun p => validateAlgorithmTree p.alg p.name c n) ps :=
  each_map _ _ _

theorem check_above (n : Nat) (s : Option ScopeCtx) :
    each (check n) (above s) = match s with
      | none => .ok ()
      | some s => validateScopeTree s n := by
  cases s with
  | none => rfl
  | some s => exact each_one _ _

theorem check_level (n : Nat) (s : ScopeCtx) (c : List Algorithm) (t : Ident) :
    check n ⟨.level s,c,t⟩ = each (check n) (below ⟨.level s,c,t⟩) := by
  change validateScopeTree s n = _
  rw [validateScopeTree.eq_def]
  obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
  simp only [below,each,each_append,check_members,check_above,ScopeCtx.opens,ScopeCtx.props,
    ScopeCtx.parent,for_each]
  rw [show check n ⟨.rows op,(ScopeCtx.mk p ps op pr out bs act id).staticChain,plain⟩ = each
    (fun e => validateExprTree e (ScopeCtx.mk p ps op pr out bs act id).staticChain n) op from rfl]
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  cases p <;> rfl

theorem check_opens (n : Nat) (op : List Expr) (c : List Algorithm) (t : Ident) :
    check n ⟨.rows op,c,t⟩ = each (fun e => validateExprTree e c n) op := rfl

theorem leaf_ok (n : Nat) (c : List Algorithm) (t : Ident) : check n ⟨.leaf,c,t⟩ = .ok () := rfl

theorem check_arms (n : Nat) (bs : List CondBranch) (c : List Algorithm) (t : Ident) :
    each (check n) (bs.flatMap fun b => [⟨.leaf,c,t⟩,⟨.body b.body,c,t⟩]) =
      each (fun b => validateAlgorithmTree b.body t c n) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,each_append,ih]
    simp only [each,leaf_ok,then_ok]
    rfl

theorem check_body (n : Nat) (a : Algorithm) (c : List Algorithm) (t : Ident) :
    check n ⟨.body a,c,t⟩ =
      (own n ⟨.body a,c,t⟩ >>= fun _ => each (check n) (below ⟨.body a,c,t⟩)) := by
  change validateAlgorithmTree a t c n = (rules n (outer a c) t a >>= _)
  rw [validateAlgorithmTree.eq_def]
  have reset : (if a.isModuleRoot = true then [] else c) = outer a c := rfl
  simp only [reset]
  cases a with
  | mk p ps op pr out id =>
    have rest : each (check n) (below ⟨.body (.mk p ps op pr out id),c,t⟩) = (do
        each (fun e => validateExprTree e (inner (.mk p ps op pr out id) c) n) op
        each (fun p' => validateAlgorithmTree p'.alg p'.name (inner (.mk p ps op pr out id) c) n) pr
        each (fun e => validateExprTree e (inner (.mk p ps op pr out id) c) n) out
        each (check n) (above p) : Core) := by
      simp only [below,payload,each,each_append,check_members,check_opens,leaf_ok,Algorithm.opens,
        Algorithm.props,Algorithm.parent,then_ok,bind_assoc]
    rw [rest,check_above]
    unfold rules
    simp only [for_each]
    generalize (Algorithm.mk p ps op pr out id).hasSingletonSequencePattern = one
    generalize (Algorithm.mk p ps op pr out id).hasMultipleCollectingCaptures = two
    generalize (ParameterPattern.metaViolation? ps).isSome = three
    generalize (!ps.isEmpty && out.isEmpty) = four
    generalize ParameterPattern.signatureViolation? ps = five
    cases p <;> cases one <;> try rfl
    all_goals cases two <;> try rfl
    all_goals cases five with
      | none => cases three <;> cases four <;> rfl
      | some v => cases v <;> cases three <;> cases four <;> rfl
  | builtin b =>
    unfold rules
    generalize (Algorithm.builtin b).hasSingletonSequencePattern = one
    generalize (Algorithm.builtin b).hasMultipleCollectingCaptures = two
    cases one <;> cases two <;> rfl
  | conditional p op bs id =>
    have rest : each (check n) (below ⟨.body (.conditional p op bs id),c,t⟩) = (do
        each (fun e => validateExprTree e (inner (.conditional p op bs id) c) n) op
        each (fun b => validateAlgorithmTree b.body t (inner (.conditional p op bs id) c) n) bs
        each (check n) (above p) : Core) := by
      simp only [below,payload,each,each_append,check_members,check_opens,check_arms,Algorithm.opens,
        Algorithm.props,Algorithm.parent,bind_assoc]
      rfl
    rw [rest,check_above]
    unfold rules
    simp only [for_each]
    generalize (Algorithm.conditional p op bs id).hasSingletonSequencePattern = one
    generalize (Algorithm.conditional p op bs id).hasMultipleCollectingCaptures = two
    generalize (Algorithm.conditional p op bs id).hasFamilyDirectCollector = three
    generalize (Algorithm.conditional p op bs id).hasFamilyRepeatedNameIncludingCollecting = four
    cases p <;> cases one <;> cases two <;> cases three <;> cases four <;> rfl
  | «alias» p op pr e id r =>
    have rest : each (check n) (below ⟨.body (.alias p op pr e id r),c,t⟩) = (do
        each (fun x => validateExprTree x (inner (.alias p op pr e id r) c) n) op
        each (fun p' => validateAlgorithmTree p'.alg p'.name (inner (.alias p op pr e id r) c) n) pr
        validateExprTree e (inner (.alias p op pr e id r) c) n
        each (check n) (above p) : Core) := by
      simp only [below,payload,each,each_append,check_members,check_opens,Algorithm.opens,
        Algorithm.props,Algorithm.parent,then_ok,bind_assoc]
      rfl
    rw [rest,check_above]
    unfold rules
    simp only [for_each]
    generalize (Algorithm.alias p op pr e id r).hasSingletonSequencePattern = one
    generalize (Algorithm.alias p op pr e id r).hasMultipleCollectingCaptures = two
    generalize (!(e.isStaticAliasPath || e.isRuntimeAliasRow)) = three
    generalize staticAliasCycle n (outer (Algorithm.alias p op pr e id r) c)
      (Algorithm.alias p op pr e id r) = four
    cases p <;> cases one <;> cases two <;> cases three <;> cases four <;> rfl

/-- The validation of a place. -/
theorem check_eq (n : Nat) (j : Job) :
    check n j = (own n j >>= fun _ => each (check n) (below j)) := by
  obtain ⟨it,c,t⟩ := j
  cases it with
  | expr e => exact check_expr n e c t
  | rows es =>
    change each (fun e => validateExprTree e c n) es = each (check n) (es.map _)
    rw [each_map]
    rfl
  | body a => exact check_body n a c t
  | level s => exact check_level n s c t
  | leaf => rfl

end RustM4.CoreTree
