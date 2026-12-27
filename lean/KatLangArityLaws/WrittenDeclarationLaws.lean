import KatLangArityLaws.WrittenTargetView

open KatLang

/-!
# FWD-03: what the one declaration rule decides

THE ONE DECLARATION RULE holds two occurrences of one declaration identity to one written declaration
(`declarationDifference?`). Every comparison it makes of a written part is structural, and this module
proves what each decides, for every two inputs.

* **Patterns** (§ 1). Two clause heads agree exactly when they are equal (`clausePatternsAgree_iff`), and
  so do two parameter lists (`parameterPatternListsAgree_iff`).
* **Written expressions** (§ 2). Two expressions are one exactly when their written views are equal
  (`WrittenTargetView.agree_iff`) and their blocks are wired alike (`writtenExprsAgree_iff`); two ordered
  lists, position by position (`writtenExprListsAgree_iff`).
* **Own declarations and branches** (§ 3). Two own declarations are one exactly when their names,
  visibilities, exposures and owner metadata are equal and their algorithms are one declaration wired alike
  (`declarationMembersAgree_iff`); two ordered lists, position by position
  (`declarationMemberListsAgree_iff`). Two branch lists are one exactly when their heads are one list, their
  bodies one list of declarations, and the bodies are wired alike (`declarationBranchesAgree_iff`).
* **The part a difference names** (§ 4). Two algorithms with output rows differ in their parameters
  exactly when the parameter lists are not equal, whatever the rows hold, and in their output only over
  equal parameter lists (`bodyDifference_parameters_iff`, `bodyDifference_output_iff`). The same, with the
  own lists read before them, holds of the whole comparison (`difference_parameters_iff`,
  `difference_output_iff`, `difference_branches_iff`, `difference_aliasTarget_iff`).
* **Concrete trees** (§ 5), evaluated by the kernel through `declarationConflict?`.

How two blocks are wired is `sameBlockWiring`, and nothing here characterizes it: it compares two
declaring scopes by their identities and falls back to their printed forms when one carries none
(`sameDeclaringScope`). The laws that mention the wiring state it as a condition of its own.

The C# twin is `WrittenDeclarations.Difference`, pinned in `DeclarationAdmissionTests`,
`AliasDeclarationConflictAdmissionTests` and `AliasDeclarationFieldAdmissionTests` and, end to end through
the encoder, by HP-36, HP-37 and HP-42.
-/

namespace KatLang.WrittenDeclarationLaws

open KatLang.WrittenTargetView

/-! ## 1. Clause heads and parameter lists are compared by equality -/

mutual
  /-- Two clause heads agree exactly when they are equal, written names included: two heads that match
      the same inputs under other names are two written heads. -/
  theorem clausePatternsAgree_iff : ∀ p q : Pattern, clausePatternsAgree p q = true ↔ p = q
    | .bind _ _, q | .litInt _, q | .litString _, q | .litBool _, q => by cases q <;> simp [clausePatternsAgree]
    | .sequenceValue ps, q | .listValue ps, q => by
        cases q <;> simp [clausePatternsAgree, clausePatternListsAgree_iff ps]

  /-- Two pattern lists agree exactly when they are equal. -/
  theorem clausePatternListsAgree_iff : ∀ ps qs : List Pattern, clausePatternListsAgree ps qs = true ↔ ps = qs
    | [], qs => by cases qs <;> simp [clausePatternListsAgree]
    | p :: ps, qs => by
        cases qs <;> simp [clausePatternListsAgree, clausePatternsAgree_iff p, clausePatternListsAgree_iff ps]
end

theorem clausePatternsAgree_eq_false_iff (p q : Pattern) : clausePatternsAgree p q = false ↔ p ≠ q := by
  rw [← Bool.not_eq_true, clausePatternsAgree_iff]

mutual
  /-- Two parameter patterns agree exactly when they are equal: the shape, and a capture's name and
      kind. -/
  theorem parameterPatternsAgree_iff : ∀ p q : ParameterPattern, parameterPatternsAgree p q = true ↔ p = q
    | .capture ⟨_, _⟩, .capture ⟨_, _⟩ => by simp [parameterPatternsAgree]
    | .capture _, .sequenceValue _ | .capture _, .listValue _ | .capture _, .unpacking _ => by
        simp [parameterPatternsAgree]
    | .sequenceValue ps, q | .listValue ps, q | .unpacking ps, q => by
        cases q <;> simp [parameterPatternsAgree, parameterPatternListsAgree_iff ps]

  /-- Two parameter lists agree exactly when they are equal: the comparison of
      `declarationBodyDifference?`. -/
  theorem parameterPatternListsAgree_iff : ∀ ps qs : List ParameterPattern,
      parameterPatternListsAgree ps qs = true ↔ ps = qs
    | [], qs => by cases qs <;> simp [parameterPatternListsAgree]
    | p :: ps, qs => by
        cases qs <;>
          simp [parameterPatternListsAgree, parameterPatternsAgree_iff p, parameterPatternListsAgree_iff ps]
end

theorem parameterPatternListsAgree_eq_false_iff (ps qs : List ParameterPattern) :
    parameterPatternListsAgree ps qs = false ↔ ps ≠ qs := by
  rw [← Bool.not_eq_true, parameterPatternListsAgree_iff]

/-! ## 2. Written expressions with their wiring -/

/-- Two block lists are wired alike exactly when they have one length and every two blocks at one
    position are (`sameBlockWiring`). -/
theorem blocksWiredAlike_iff : ∀ as bs : List Algorithm,
    blocksWiredAlike as bs = true ↔ as.length = bs.length ∧ ∀ p ∈ as.zip bs, sameBlockWiring p.1 p.2 = true
  | [], bs => by cases bs <;> simp [blocksWiredAlike]
  | _ :: _, [] => by simp [blocksWiredAlike]
  | a :: as, b :: bs => by
      simp only [blocksWiredAlike, Bool.and_eq_true, blocksWiredAlike_iff as bs, List.length_cons,
        Nat.add_right_cancel_iff, List.zip_cons_cons, List.forall_mem_cons]
      constructor <;> (rintro ⟨h, h', h''⟩; exact ⟨h', h, h''⟩)

/-- ONE WRITTEN EXPRESSION: equal written views, and blocks wired alike in the order of the walk. The
    wiring is a condition of its own: two equal views can hold blocks pre-wired under two scopes. -/
theorem writtenExprsAgree_iff (x y : Expr) :
    writtenExprsAgree x y = true ↔
      x.writtenTargetView = y.writtenTargetView ∧ blocksWiredAlike x.writtenBlocks y.writtenBlocks = true := by
  simp [writtenExprsAgree, agree_iff]

/-- Two lists of written expressions agree exactly when their views are one list (one length, one
    order, one multiplicity) and the blocks of every two expressions at one position are wired alike. -/
theorem writtenExprListsAgree_iff : ∀ xs ys : List Expr,
    writtenExprListsAgree xs ys = true ↔
      xs.map Expr.writtenTargetView = ys.map Expr.writtenTargetView ∧
        ∀ p ∈ xs.zip ys, blocksWiredAlike p.1.writtenBlocks p.2.writtenBlocks = true
  | [], ys => by cases ys <;> simp [writtenExprListsAgree]
  | _ :: _, [] => by simp [writtenExprListsAgree]
  | x :: xs, y :: ys => by
      simp only [writtenExprListsAgree, Bool.and_eq_true, writtenExprsAgree_iff, writtenExprListsAgree_iff xs ys,
        List.map_cons, List.cons.injEq, List.zip_cons_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨⟨h, w⟩, h', w'⟩; exact ⟨⟨h, h'⟩, w, w'⟩
      · rintro ⟨⟨h, h'⟩, w, w'⟩; exact ⟨⟨h, w⟩, h', w'⟩

/-! ## 3. Own declarations and branches -/

/-- Two own declarations are one exactly when they have one name, visibility, exposure and normalized owner
    metadata, and their algorithms are one declaration wired alike. The property's own identity and the
    algorithm's body take no part. -/
theorem declarationMembersAgree_iff (p q : PropDef) :
    declarationMembersAgree p q = true ↔
      p.name = q.name ∧ p.isPublic = q.isPublic ∧ p.exposure = q.exposure ∧
        p.aliasMemberOwnerDepths = q.aliasMemberOwnerDepths ∧
        (Expr.algorithmExpr p.alg).writtenTargetView = (Expr.algorithmExpr q.alg).writtenTargetView ∧
        sameBlockWiring p.alg q.alg = true := by
  simp [declarationMembersAgree, aliasMembersAgree, agree_iff, and_assoc]

/-- Two lists of own declarations agree exactly when they have one length and every two declarations at one
    position are one. -/
theorem declarationMemberListsAgree_iff : ∀ ps qs : List PropDef,
    declarationMemberListsAgree ps qs = true ↔
      ps.length = qs.length ∧ ∀ p ∈ ps.zip qs, declarationMembersAgree p.1 p.2 = true
  | [], qs => by cases qs <;> simp [declarationMemberListsAgree]
  | _ :: _, [] => by simp [declarationMemberListsAgree]
  | p :: ps, q :: qs => by
      simp only [declarationMemberListsAgree, Bool.and_eq_true, declarationMemberListsAgree_iff ps qs,
        List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.forall_mem_cons]
      constructor <;> (rintro ⟨h, h', h''⟩; exact ⟨h', h, h''⟩)

/-- Two branch lists agree as written exactly when they hold one ordered list of heads and one ordered
    list of body declarations. -/
theorem branchListsAgree_iff : ∀ bs cs : List CondBranch,
    branchListsAgree bs cs = true ↔
      bs.map (·.pattern) = cs.map (·.pattern) ∧
        bs.map (fun b => (Expr.algorithmExpr b.body).writtenTargetView) =
          cs.map (fun c => (Expr.algorithmExpr c.body).writtenTargetView)
  | [], cs => by cases cs <;> simp [branchListsAgree]
  | _ :: _, [] => by simp [branchListsAgree]
  | b :: bs, c :: cs => by
      simp only [branchListsAgree, Bool.and_eq_true, agree_iff, clausePatternsAgree_iff, branchListsAgree_iff bs cs,
        List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨⟨h, p⟩, p', h'⟩; exact ⟨⟨p, p'⟩, h, h'⟩
      · rintro ⟨⟨p, p'⟩, h, h'⟩; exact ⟨⟨h, p⟩, p', h'⟩

/-- The branches of two occurrences agree exactly when their heads are one list, their bodies are one
    list of declarations, and the bodies are wired alike, position by position. -/
theorem declarationBranchesAgree_iff (bs cs : List CondBranch) :
    declarationBranchesAgree bs cs = true ↔
      bs.map (·.pattern) = cs.map (·.pattern) ∧
        bs.map (fun b => (Expr.algorithmExpr b.body).writtenTargetView) =
          cs.map (fun c => (Expr.algorithmExpr c.body).writtenTargetView) ∧
        blocksWiredAlike (bs.map (·.body)) (cs.map (·.body)) = true := by
  simp [declarationBranchesAgree, branchListsAgree_iff, and_assoc]

/-! ## 4. The part a body difference names -/

section Rows
variable (host host' : Option ScopeCtx) (ps qs : List ParameterPattern) (opens opens' : List Expr)
  (props props' : List PropDef) (rows rows' : List Expr) (id id' : Option PropertyIdentity)

/-- Two algorithms with output rows differ in their PARAMETERS exactly when their parameter lists are
    not equal, whatever their rows: the parameters are read first. -/
theorem bodyDifference_parameters_iff :
    declarationBodyDifference? (.mk host ps opens props rows id) (.mk host' qs opens' props' rows' id') =
      some .parameters ↔ ps ≠ qs := by
  rw [ne_eq, ← parameterPatternListsAgree_iff]
  simp only [declarationBodyDifference?]
  cases parameterPatternListsAgree ps qs <;> cases writtenExprListsAgree rows rows' <;> simp

/-- They differ in their OUTPUT exactly when their parameter lists are equal and their rows disagree. -/
theorem bodyDifference_output_iff :
    declarationBodyDifference? (.mk host ps opens props rows id) (.mk host' qs opens' props' rows' id') =
      some .output ↔ ps = qs ∧ writtenExprListsAgree rows rows' = false := by
  rw [← parameterPatternListsAgree_iff]
  simp only [declarationBodyDifference?]
  cases parameterPatternListsAgree ps qs <;> cases writtenExprListsAgree rows rows' <;> simp

/-- Their bodies are one exactly when both parts agree. -/
theorem bodyDifference_rows_none_iff :
    declarationBodyDifference? (.mk host ps opens props rows id) (.mk host' qs opens' props' rows' id') =
      none ↔ ps = qs ∧ writtenExprListsAgree rows rows' = true := by
  rw [← parameterPatternListsAgree_iff]
  simp only [declarationBodyDifference?]
  cases parameterPatternListsAgree ps qs <;> cases writtenExprListsAgree rows rows' <;> simp

/-- THE PARAMETER DECISION of the one comparison: two occurrences with output rows differ in their
    parameters exactly when their own declarations and own `open` targets agree and their parameter lists
    are not equal. -/
theorem difference_parameters_iff {a b : DeclarationOccurrence}
    (ha : a.algorithm = some (.mk host ps opens props rows id))
    (hb : b.algorithm = some (.mk host' qs opens' props' rows' id')) :
    declarationDifference? a b = some .parameters ↔
      declarationMemberListsAgree a.props b.props = true ∧ writtenExprListsAgree a.opens b.opens = true ∧ ps ≠ qs := by
  rw [← bodyDifference_parameters_iff host host' ps qs opens opens' props props' rows rows' id id']
  simp only [declarationDifference?, ha, hb]
  cases declarationMemberListsAgree a.props b.props <;> cases writtenExprListsAgree a.opens b.opens <;> simp

/-- THE OUTPUT DECISION: their own lists agree, their parameter lists are equal and their rows
    disagree. -/
theorem difference_output_iff {a b : DeclarationOccurrence}
    (ha : a.algorithm = some (.mk host ps opens props rows id))
    (hb : b.algorithm = some (.mk host' qs opens' props' rows' id')) :
    declarationDifference? a b = some .output ↔
      declarationMemberListsAgree a.props b.props = true ∧ writtenExprListsAgree a.opens b.opens = true ∧
        ps = qs ∧ writtenExprListsAgree rows rows' = false := by
  rw [← bodyDifference_output_iff host host' ps qs opens opens' props props' rows rows' id id']
  simp only [declarationDifference?, ha, hb]
  cases declarationMemberListsAgree a.props b.props <;> cases writtenExprListsAgree a.opens b.opens <;> simp
end Rows

section Families
variable (host host' : Option ScopeCtx) (opens opens' : List Expr) (bs cs : List CondBranch)
  (id id' : Option PropertyIdentity)

/-- THE BRANCH DECISION: two clause families whose own `open` targets agree differ in their branches
    exactly when the branches disagree (`declarationBranchesAgree_iff`). -/
theorem difference_branches_iff {a b : DeclarationOccurrence}
    (ha : a.algorithm = some (.conditional host opens bs id))
    (hb : b.algorithm = some (.conditional host' opens' cs id')) :
    declarationDifference? a b = some .branches ↔
      declarationMemberListsAgree a.props b.props = true ∧ writtenExprListsAgree a.opens b.opens = true ∧
        declarationBranchesAgree bs cs = false := by
  simp only [declarationDifference?, declarationBodyDifference?, ha, hb]
  cases declarationMemberListsAgree a.props b.props <;> cases writtenExprListsAgree a.opens b.opens <;>
    cases declarationBranchesAgree bs cs <;> simp
end Families

/-- THE TARGET DECISION: two aliases of one declaration differ in their targets exactly when the two
    targets are not one written expression, whatever else differs. -/
theorem difference_aliasTarget_iff {a b : DeclarationOccurrence} (host host' : Option ScopeCtx)
    (opens opens' : List Expr) (props props' : List PropDef) (target target' : Expr)
    (id id' : Option PropertyIdentity) (reference reference' : Bool)
    (ha : a.algorithm = some (.alias host opens props target id reference))
    (hb : b.algorithm = some (.alias host' opens' props' target' id' reference')) :
    declarationDifference? a b =
        some (.aliasTarget (aliasDeclarationTargetName target) (aliasDeclarationTargetName target')) ↔
      ¬(target.writtenTargetView = target'.writtenTargetView ∧
        blocksWiredAlike target.writtenBlocks target'.writtenBlocks = true) := by
  rw [← writtenExprsAgree_iff]
  simp only [declarationDifference?, ha, hb]
  cases writtenExprsAgree target target' <;> cases reference <;> cases reference' <;>
    cases writtenExprListsAgree a.opens b.opens <;> cases declarationMemberListsAgree a.props b.props <;> simp

/-! ## 5. Concrete trees

What the rule reports, evaluated by the kernel. The regression tables are in
`CoreTests/DeclarationIdentityCoherence.lean` §§ 9–11. -/

namespace Examples

/-- The declaration `id` with the parameters `ps` and the one row `truth`. -/
def user (id : Nat) (truth : Bool) (ps : List ParameterPattern := []) : Algorithm :=
  .mk none ps [] [] [.boolLiteral truth] (some (.shared id))

/-- Declaration 14, a clause family with the one head `head` over declaration 15. -/
def family (head : Pattern) : Algorithm := .conditional none [] [⟨head, user 15 true⟩] (some (.shared 14))

/-- Declaration 14, an alias of `target`. -/
def aliasOf (target : Expr) : Algorithm := .alias none [] [] target (some (.shared 14))

/-- What the rule reports for a tree that writes `a` and then `b`. -/
def reported (a b : Algorithm) : Option DeclarationField :=
  declarationConflict? (.listLiteral [.algorithmExpr a, .algorithmExpr b])

example : reported (user 14 true) (user 14 true) = none := by decide +kernel
example : reported (user 14 true) (user 15 false) = none := by decide +kernel
example : reported (user 14 true) (user 14 false) = some .output := by decide +kernel
example : reported (user 14 true [.capture ⟨"x", .normal⟩]) (user 14 true [.capture ⟨"x", .normal⟩]) = none := by
  decide +kernel
example : reported (user 14 true [.capture ⟨"x", .normal⟩]) (user 14 false [.capture ⟨"x", .collecting⟩]) =
    some .parameters := by decide +kernel
example : reported (family (.bind "x")) (family (.bind "x")) = none := by decide +kernel
example : reported (family (.bind "x")) (family (.bind "y")) = some .branches := by decide +kernel
example : reported (aliasOf (.resolve "C")) (aliasOf (.resolve "C")) = none := by decide +kernel
example : (reported (aliasOf (.resolve "C")) (aliasOf (.param "C")) matches some (.aliasTarget ..)) = true := by
  decide +kernel

/-- The laws apply to every written form: whatever the rows, two different parameter lists of one
    declaration are a difference in its parameters. -/
example (ps qs : List ParameterPattern) (h : ps ≠ qs) (rows rows' : List Expr) (d : Option PropertyIdentity) :
    declarationDifference? ⟨d, some (.mk none ps [] [] rows d), [], []⟩ ⟨d, some (.mk none qs [] [] rows' d), [], []⟩ =
      some .parameters :=
  (difference_parameters_iff none none ps qs [] [] [] [] rows rows' d d rfl rfl).mpr ⟨rfl, rfl, h⟩

end Examples

/-! ## 6. Axioms -/

/-- info: 'KatLang.WrittenDeclarationLaws.clausePatternsAgree_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms clausePatternsAgree_iff

/-- info: 'KatLang.WrittenDeclarationLaws.parameterPatternListsAgree_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms parameterPatternListsAgree_iff

/-- info: 'KatLang.WrittenDeclarationLaws.branchListsAgree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branchListsAgree_iff

end KatLang.WrittenDeclarationLaws
