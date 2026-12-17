import KatLangArityLaws.AdmittedSet

open KatLang

/-!
# E-6: the duplicate name rule of the public admission check

The public admission check refuses a tree in which any declaration level declares a name more than once
(`duplicateNameViolation?`, `AdmissionViolation.duplicateProperty`, the structured error
`Error.duplicateProperty`; owner decision of 2026-12-10, option A-1). The levels are every algorithm and
every host-supplied parent scope of the tree in the order of the one declaration rule's traversal
(`declarationOccurrencesExpr`), whether or not a run would read them; the reported name is the first
repeated name of the first such level. The rule compares names and evaluates nothing.

* **What the rule reports** (§ 1): its violation names a level of the tree and that level's first
  repeated name (`duplicateNameViolation?_some`), and it passes exactly the trees whose every level
  declares each name once (`duplicateNameViolation?_eq_none_iff`). That the public check and run apply
  it is `AdmittedSet`'s: an admitted tree passes it (`checkProgramAdmission_ok_iff`), and a tree that
  passes the earlier rules and breaks this one is refused with the entry state
  (`public_refused_duplicateName`).
* **The programs** (§ 2), checked by compiled evaluation (`#guard`). A level that declares `D` twice and
  that no row reads (`unread`), a clause body no call selects (`family`), an alias's own declarations
  (`aliasOwn`), a host-supplied parent level (`hostLevel`, `shadowedHostLevel`) and an opened provider
  (`openedProvider`): the public run refuses each from the entry state. A row that would fail before
  the duplicate is read (`(1 / 0), Mid.D`) is not reached. The order against the neighbouring
  admission rules is pinned once: a declaration conflict is reported before a duplicate, and a
  duplicate before a violation of the walk. Trees that declare each name once per level run: the same
  name in two levels, and the clauses of one clause group.

The evaluator's lookups state no duplicate refusal of their own. That no run of an admitted program
meets a level that repeats a name is not proved: it needs the invariant that every level a run reaches
is a level of the admitted tree or of the prelude, which this module does not state.
-/

namespace KatLang.DuplicateNameAdmission

/-! ## 1. What the rule reports -/

/-- The rule's violation names a declaration level of the tree and that level's first repeated name. -/
theorem duplicateNameViolation?_some {e : Expr} {v : AdmissionViolation}
    (h : duplicateNameViolation? e = some v) :
    ∃ level ∈ declarationOccurrencesExpr e, ∃ name,
      Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) = some name ∧
        v = .duplicateProperty name := by
  unfold duplicateNameViolation? at h
  obtain ⟨level, hmem, hlevel⟩ := List.exists_of_findSome?_eq_some h
  cases hn : Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) with
  | none => rw [hn] at hlevel; cases hlevel
  | some name =>
    rw [hn] at hlevel
    exact ⟨level, hmem, name, hn, (Option.some.inj hlevel).symm⟩

/-- The rule passes exactly the trees whose every declaration level declares each name once. -/
theorem duplicateNameViolation?_eq_none_iff (e : Expr) :
    duplicateNameViolation? e = none ↔
      ∀ level ∈ declarationOccurrencesExpr e,
        Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) = none := by
  unfold duplicateNameViolation?
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h level hmem
    have hlevel := h level hmem
    cases hn : Algorithm.findDuplicatePropName.firstDuplicateName (level.props.map (·.name)) with
    | none => rfl
    | some name => rw [hn] at hlevel; cases hlevel
  · intro h level hmem
    rw [h level hmem]
    rfl

/-! ## 2. The programs -/

namespace Witness

/-- An algorithm that returns `n`. -/
def returning (n : Int) : Algorithm := .mk none [] [] [] [.num n]

/-- A declaration of `name` returning `n`. -/
def decl (name : Ident) (n : Int) (isPublic : Bool := true) : PropDef :=
  { name := name, alg := returning n, isPublic := isPublic }

/-- The level `{ D = 1 / D = 2 / 0 }`, with the visibility of each declaration. -/
def twoD (firstPublic secondPublic : Bool) : Algorithm :=
  .mk none [] [] [decl "D" 1 firstPublic, decl "D" 2 secondPublic] [.num 0]

/-- A program root over the declarations `props` and the rows `rows`. -/
def program (props : List PropDef) (rows : List Expr) : Expr :=
  .algorithmExpr (.mk none [] [] props rows)

/-- THE UNREAD LEVEL (review A-U1): `Mid = { D = 1 / D = 2 / 0 }` and the row `5`. Nothing reads `Mid`. -/
def unread (firstPublic secondPublic : Bool) : Expr :=
  program [{ name := "Mid", alg := twoD firstPublic secondPublic, isPublic := true }] [.num 5]

/-- A ROW THAT FAILS FIRST (review A-U11): the rows `(1 / 0)` and `Mid.D` over two `D`. -/
def failingRowFirst : Expr :=
  program [{ name := "Mid", alg := twoD true true, isPublic := true }]
    [.binary .div (.num 1) (.num 0), .dotCall (.resolve "Mid") "D" none]

/-- The root opens a block whose written parent is the host-supplied level `props`, and returns the
    block's public `Run`, whose rows are `rows`; `members` are the block's other declarations. -/
def openedThrough (props : List PropDef) (rows : List Expr) (members : List PropDef := []) : Expr :=
  .algorithmExpr (.mk none []
    [.algorithmExpr (.mk (some (.mk none [] [] props [] [] none none)) [] []
      ({ name := "Run", alg := .mk none [] [] [] rows, isPublic := true } :: members) [])]
    [] [.resolve "Run"])

/-- A HOST-SUPPLIED PARENT LEVEL (review A-U6): the level declares `W`, `V = 5` and `W` again; a child
    reads `V`. -/
def hostLevel : Expr := openedThrough [decl "W" 1, decl "V" 5, decl "W" 2] [.resolve "V"]

/-- A SHADOWED HOST LEVEL (review A-U14): the level declares `V` twice and the child reads its own
    `V = 7`. -/
def shadowedHostLevel : Expr := openedThrough [decl "V" 1, decl "V" 2] [.resolve "V"] [decl "V" 7]

/-- A CLAUSE FAMILY (review A-U10): `Fam(0) = 1` and `Fam(n) = { D = 1 / D = 2 / n }`, called with
    `arg`. -/
def family (arg : Int) : Expr :=
  program [{ name := "Fam", isPublic := true, alg := .conditional none [] [
    ⟨.litInt 0, returning 1⟩,
    ⟨.bind "n", .mk none [] [] [decl "D" 1, decl "D" 2] [.param "n"]⟩] }]
    [.call (.resolve "Fam") [.num arg]]

/-- A CLAUSE GROUP IS ONE DECLARATION: `F(0) = 1` and `F(n) = n` are the two clauses of the one
    property `F`, called with `arg`. -/
def clauseGroup (arg : Int) : Expr :=
  program [{ name := "F", isPublic := true, alg := .conditional none [] [
    ⟨.litInt 0, returning 1⟩,
    ⟨.bind "n", .mk none [] [] [] [.param "n"]⟩] }]
    [.call (.resolve "F") [.num arg]]

/-- AN ALIAS'S OWN DECLARATIONS (review A-U13): `A = T` declares its own `X` twice; nothing reads it. -/
def aliasOwn (transparent : Bool) : Expr :=
  program
    [decl "T" 9,
     { name := "A", alg := .alias none [] [decl "X" 1, decl "X" 2] (.resolve "T") none transparent, isPublic := true }]
    [.num 5]

/-- AN OPENED PROVIDER (review A-U7, A-U7p, A-U7q): `Mid` declares `ds`, and `Inner = { open Mid / D }`
    reads `D` through the open. -/
def openedProvider (ds : List PropDef) : Expr :=
  program
    [{ name := "Mid", isPublic := true, alg := .mk none [] [] ds [.num 0] },
     { name := "Inner", isPublic := true, alg := .mk none [] [.resolve "Mid"] [] [.resolve "D"] }]
    [.resolve "Inner"]

/-- ONE NAME IN TWO LEVELS: the root declares `D = 7` and `Mid = { D = 1 / 0 }`, and reads `D` and
    `Mid.D`. No level declares a name twice. -/
def oneNameTwoLevels : Expr :=
  program
    [decl "D" 7,
     { name := "Mid", alg := .mk none [] [] [decl "D" 1] [.num 0], isPublic := true }]
    [.resolve "D", .dotCall (.resolve "Mid") "D" none]

/-- THE FIRST REPEATED NAME OF A LEVEL: `A`, `B`, `B`, `A`. `B` is the first declaration that an earlier
    declaration of the level already has. -/
def firstRepeated : Expr :=
  program [decl "A" 1, decl "B" 2, decl "B" 3, decl "A" 4] [.num 5]

/-- THE FIRST LEVEL: `First = { X = 1 / X = 2 / 0 }` before `Second = { Y = 1 / Y = 2 / 0 }`. -/
def firstLevel : Expr :=
  program
    [{ name := "First", alg := .mk none [] [] [decl "X" 1, decl "X" 2] [.num 0], isPublic := true },
     { name := "Second", alg := .mk none [] [] [decl "Y" 1, decl "Y" 2] [.num 0], isPublic := true }]
    [.num 5]

/-- A DECLARED LEVEL BEFORE THE PARENT LEVEL: the root's written parent declares `W` twice and the
    root's `Mid` declares `D` twice. The traversal reaches a level's declarations before its parent. -/
def declaredBeforeParent : Expr :=
  .algorithmExpr (.mk
    (some (.mk none [] [] [decl "W" 1, decl "W" 2] [] [] none none))
    [] [] [{ name := "Mid", alg := twoD true true, isPublic := true }] [.num 5])

/-- AN EARLIER RULE FIRST: `A` and `B` hold different bodies under one declaration identity (the one
    declaration rule) and `Mid` declares `D` twice. -/
def bodyConflictAndDuplicate : Expr :=
  program
    [{ name := "A", alg := .mk none [] [] [] [.num 10] (some (.shared 7)), isPublic := true },
     { name := "B", alg := .mk none [] [] [] [.num 20] (some (.shared 7)), isPublic := true },
     { name := "Mid", alg := twoD true true, isPublic := true }]
    [.num 5]

/-- THE WALK AFTER: `F` has a written parameter and no output (a violation of the walk) and `Mid`
    declares `D` twice. -/
def walkViolationAndDuplicate : Expr :=
  program
    [{ name := "F", alg := .mk none (Algorithm.normalParameters ["x"]) [] [] [], isPublic := true },
     { name := "Mid", alg := twoD true true, isPublic := true }]
    [.num 5]

/-- The neutral value of a run. -/
def observe (run : EvalM Result) : String :=
  match run.runState EvalState.empty with
  | (.ok r, _) => reprStr r
  | (.error err, _) => reprStr err
  | (.incomplete, _) => "incomplete"

/-- The run's state is the entry state: nothing was looked up, evaluated or published. -/
def leavesEmpty (run : EvalM Result) : Bool :=
  match run.runState EvalState.empty with
  | (_, s) => reprStr s == reprStr EvalState.empty

def five : String := reprStr (Result.atom 5)
def duplicate (name : Ident) : String := reprStr (Error.duplicateProperty name)

-- THE UNREAD LEVEL, in every visibility of its two declarations: the run refuses the tree with the
-- repeated name, from the entry state. Visibility takes no part.
#guard [(true, true), (true, false), (false, true), (false, false)].all fun (first, second) =>
  observe (runResultM (unread first second)) == duplicate "D" && leavesEmpty (runResultM (unread first second))
-- A ROW THAT FAILS FIRST: the run reports the duplicate, before any row.
#guard observe (runResultM failingRowFirst) == duplicate "D"
#guard leavesEmpty (runResultM failingRowFirst)
-- A HOST-SUPPLIED PARENT LEVEL, whether the repeated name is read, or shadowed by the child's own.
#guard observe (runResultM hostLevel) == duplicate "W"
#guard leavesEmpty (runResultM hostLevel)
#guard observe (runResultM shadowedHostLevel) == duplicate "V"
-- A CLAUSE BODY NO CALL SELECTS: the run refuses the tree whatever the call.
#guard [0, 7].all fun arg => observe (runResultM (family arg)) == duplicate "D" && leavesEmpty (runResultM (family arg))
-- A CLAUSE GROUP is one declaration of its name: `F(0)` is `1` and `F(7)` is `7`.
#guard [(0, 1), (7, 7)].all fun (arg, value) =>
  observe (runResultM (clauseGroup arg)) == reprStr (Result.atom value)
-- AN ALIAS'S OWN DECLARATIONS, of a transparent reference and of a carrier.
#guard [true, false].all fun transparent =>
  observe (runResultM (aliasOwn transparent)) == duplicate "X" && leavesEmpty (runResultM (aliasOwn transparent))
-- AN OPENED PROVIDER, in every order and visibility of its two declarations.
#guard [[decl "D" 1, decl "D" 2], [decl "D" 2, decl "D" 1], [decl "D" 1 false, decl "D" 2],
    [decl "D" 1, decl "D" 2 false]].all fun ds =>
  observe (runResultM (openedProvider ds)) == duplicate "D" && leavesEmpty (runResultM (openedProvider ds))
-- ONE NAME IN TWO LEVELS is no duplicate: the run returns `(7, 1)`.
#guard observe (runResultM oneNameTwoLevels) == reprStr (Result.sequenceValue [.atom 7, .atom 1])
-- THE REPORTED NAME: the first repeated name of the first level in traversal order, a declared level
-- before the parent level.
#guard observe (runResultM firstRepeated) == duplicate "B"
#guard observe (runResultM firstLevel) == duplicate "X"
#guard observe (runResultM declaredBeforeParent) == duplicate "D"

/-- Whether an admission check refuses with `v`. -/
def refusedBy (check : Except AdmissionViolation Unit) (v : AdmissionViolation) : Bool :=
  match check with
  | .error w => w == v
  | .ok _ => false

/-- Whether an admission check admits. -/
def admittedBy (check : Except AdmissionViolation Unit) : Bool :=
  match check with
  | .ok _ => true
  | .error _ => false

-- The admission checks themselves, without a run: the program check and the algorithm-level check.
#guard refusedBy (checkProgramAdmission (unread true true)) (.duplicateProperty "D")
#guard refusedBy (checkAlgorithmAdmission (twoD true false)) (.duplicateProperty "D")
-- THE ORDER AGAINST THE NEIGHBOURING RULES, pinned once. The one declaration rule comes first: a tree
-- that breaks it and declares a name twice reports the declaration conflict.
#guard refusedBy (checkProgramAdmission bodyConflictAndDuplicate) (.declarationConflict .output)
-- The walk comes after: a tree that breaks it and declares a name twice reports the duplicate.
#guard refusedBy (checkProgramAdmission walkViolationAndDuplicate) (.duplicateProperty "D")
-- The prelude declares each name once.
#guard preludeAlg.findDuplicatePropName == none

-- WIDE LEVELS. Compiled code decides a level's repeated name through the sorted test
-- (`Algorithm.firstDuplicateName_eq_sorted`), which answers what the ordered scan answers.

/-- The names `P0`, …, `P(n-1)`. -/
def wideNames (n : Nat) : List Ident := (List.range n).map fun i => s!"P{i}"

/-- A level that declares `names`, one declaration each. -/
def wideLevel (names : List Ident) : Algorithm :=
  .mk none [] [] (names.map fun name => decl name 0) [.num 0]

/-- `Mid = <wideLevel names>` and the row `5`: nothing reads `Mid`. -/
def unreadWide (names : List Ident) : Expr :=
  program [{ name := "Mid", alg := wideLevel names, isPublic := true }] [.num 5]

-- An unread level of 2,000 names is admitted when no name repeats, and refused for its first repeated
-- name wherever the repeat stands — first, in the middle, last — and for the earlier of two repeats.
#guard admittedBy (checkProgramAdmission (unreadWide (wideNames 2000)))
#guard observe (runResultM (unreadWide (wideNames 2000))) == five
#guard refusedBy (checkProgramAdmission (unreadWide ("P7" :: wideNames 2000))) (.duplicateProperty "P7")
#guard refusedBy (checkProgramAdmission (unreadWide (wideNames 1000 ++ ["P3"] ++ (wideNames 2000).drop 1000)))
  (.duplicateProperty "P3")
#guard refusedBy (checkProgramAdmission (unreadWide (wideNames 2000 ++ ["P1999"]))) (.duplicateProperty "P1999")
#guard refusedBy (checkProgramAdmission (unreadWide (wideNames 2000 ++ ["P5", "P4"]))) (.duplicateProperty "P5")
-- The sorted test agrees with the ordered scan at every position of one repeat. An algorithm's own
-- question (`Algorithm.findDuplicatePropName`) was compiled before the theorem and runs the ordered
-- scan itself.
#guard (List.range 41).all fun position =>
  let names := (wideNames 40).take position ++ ["P9"] ++ (wideNames 40).drop position
  Algorithm.firstDuplicateNameSorted names == (wideLevel names).findDuplicatePropName
#guard Algorithm.firstDuplicateNameSorted (wideNames 40) == (wideLevel (wideNames 40)).findDuplicatePropName

end Witness

/-! ## 3. Axioms -/

/-- info: 'KatLang.Algorithm.firstDuplicateName_eq_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Algorithm.firstDuplicateName_eq_sorted

end KatLang.DuplicateNameAdmission
