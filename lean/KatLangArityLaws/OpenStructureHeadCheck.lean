import KatLangArityLaws.ParentPropertyLookup
import KatLangArityLaws.DuplicateNameAdmission

open KatLang

/-!
# Guards: a static reference's head in `openStructure` (ledger E-29)

`openStructure` reads an `open` target's structure by following transparent references. A reference whose static
target path starts with a name, `R = M` or `R = M.N`, selects its head with `lookupLexicalDirect`: the reference's
own declarations first, then the chain it is declared in, where the nearest level that declares the name answers with
its first declaration, wired under that level (`ParentPropertyLookup.lookupLexicalDirect_eq_walk`). A name no level
declares is `unknownName`. The head is read from the REFERENCE's own level at every reference the walk reaches: the
open target itself, each reference a selection leads to, and each member step's receiver. It never reads the call
stack or the context; an `open` target's own head is selected in context (`resolveAlgForOpen`).

The walk asks no duplicate question. Admission refuses every program in which a level declares a name twice, before
any walk (`DuplicateNameAdmission.lean`).

* § 1 runs the evaluator's own walk from references wired as the direct lookup returns them: a unique head, a head
  beside the reference that shadows a farther level, the reference's own declarations, an unknown head, a member path
  and a run of references.
* § 2 runs the corpus cases HP-33c and HP-33l…o as whole programs: admission refuses each in both declaration orders,
  and each declaration alone is selected.

C# makes the same selection: `Evaluator.LookupLexicalDirect(reference, name, budget)`, asked by `OpenStructure` for a
member path's head and by `FollowOpenNameRun` for a run of bare-name references. Its name-run memo
(`ReadOpenNameRunEnd`), its chase (`OpenStructureChase`, which detects a cycle by the references it visits) and its
budget checks have no counterpart here; Lean bounds the walk by fuel (`openStructureFuel`). That correspondence is a
source reading; the differential corpus compares the outcomes.
-/

namespace KatLang.OpenStructureHeadCheck

/-! ## 1. The walk from a reference wired as the direct lookup returns it -/

/-- A declaration of `M` whose public member `A` is `k`, as in HP-33l. -/
def mA (k : Int) : PropDef := privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num k])] [])

/-- The member `N` of `mN k`, whose public member `K` is `k`. -/
def nK (k : Int) : Algorithm := alg [] [] [publicProp "K" (alg [] [] [] [.num k])] []

/-- A declaration of `M` whose member path `N.K` is `k`, as in HP-33m and HP-33o. -/
def mN (k : Int) : PropDef := privateProp "M" (alg [] [] [publicProp "N" (nK k)] [])

/-- The farther host level of token 0, declaring `ms`. -/
def farLevel (ms : List PropDef) : ScopeCtx := .mk none [] [] ms [] [] none (some (.host 0))

/-- The nearer host level of token 1 under it, declaring `near` and then the reference `R` with target `t`. -/
def nearLevel (ms near : List PropDef) (t : Expr) : ScopeCtx :=
  .mk (some (farLevel ms)) [] [] (near ++ [privateProp "R" (.alias none [] [] t)]) [] [] none (some (.host 1))

/-- The reference `R`, wired under its declaring level as the direct lookup returns it. -/
def wiredR (ms near : List PropDef) (t : Expr) : Algorithm :=
  Algorithm.withParent (some (nearLevel ms near t)) (.alias none [] [] t)

/-- The evaluator's walk from `a`, with its fuel for it, as one string. -/
def walk (a : Algorithm) : String :=
  match runEvalM (openStructure (openStructureFuel a) EvalCtx.empty a) with
  | .ok (provider, admissions) => s!"ok {reprStr provider} admissions={admissions.length}"
  | .error e => s!"err {reprStr e}"

/-- The walk selects `provider` and admits nothing. -/
def selects (provider : Algorithm) : String := s!"ok {reprStr provider} admissions=0"

/-- The walk is refused with `e`. -/
def refuses (e : Error) : String := s!"err {reprStr e}"

/- A unique head SELECTS its declaration, wired under the level that declares it: either one alone. -/
#guard walk (wiredR [mA 1] [] (.resolve "M")) == selects (Algorithm.withParent (some (farLevel [mA 1])) (mA 1).alg)
#guard walk (wiredR [mA 2] [] (.resolve "M")) == selects (Algorithm.withParent (some (farLevel [mA 2])) (mA 2).alg)
/- A level's FIRST declaration of a name answers the lookup. Admission refuses a level that declares one twice. -/
#guard reprStr (lookupLexicalDirect (wiredR [mA 1, mA 2] [] (.resolve "M")) "M")
  == reprStr (some (Algorithm.withParent (some (farLevel [mA 1, mA 2])) (mA 1).alg))
#guard reprStr (lookupLexicalDirect (wiredR [mA 2, mA 1] [] (.resolve "M")) "M")
  == reprStr (some (Algorithm.withParent (some (farLevel [mA 2, mA 1])) (mA 2).alg))
/- HP-33n's reference: an `M` declared beside `R` shadows the farther level's and is selected. -/
#guard walk (wiredR [mA 1, mA 2] [mA 3] (.resolve "M")) ==
  selects (Algorithm.withParent (some (nearLevel [mA 1, mA 2] [mA 3] (.resolve "M"))) (mA 3).alg)
#guard walk (wiredR [mA 2, mA 1] [mA 3] (.resolve "M")) ==
  selects (Algorithm.withParent (some (nearLevel [mA 2, mA 1] [mA 3] (.resolve "M"))) (mA 3).alg)
/- The other declarations of the declaring level change nothing. -/
#guard walk (wiredR [privateProp "W" (alg [] [] [] [.num 1]), mA 5, privateProp "W" (alg [] [] [] [.num 2])] [] (.resolve "M")) ==
  selects (Algorithm.withParent (some (farLevel [privateProp "W" (alg [] [] [] [.num 1]), mA 5, privateProp "W" (alg [] [] [] [.num 2])])) (mA 5).alg)
/- The reference's own declarations are its walk's first level (only a host-built reference has them): one there
   shadows the chain's. -/
#guard walk (Algorithm.withParent (some (farLevel [mA 1, mA 2])) (.alias none [] [mA 7] (.resolve "M"))) ==
  selects (Algorithm.childOf (Algorithm.withParent (some (farLevel [mA 1, mA 2])) (.alias none [] [mA 7] (.resolve "M"))) (mA 7).alg)
/- An unknown head: `unknownName`. -/
#guard walk (wiredR [mA 1, mA 2] [] (.resolve "Q")) == refuses (Error.unknownName "Q")
/- HP-33m's reference `R = M.N`: the member step runs from the selected `M` and selects that `M`'s `N`. -/
#guard walk (wiredR [mN 4] [] (.dotCall (.resolve "M") "N" none)) ==
  selects (childOfInContext (Algorithm.withParent (some (farLevel [mN 4])) (mN 4).alg) (nK 4) EvalCtx.empty)
#guard walk (wiredR [mN 5] [] (.dotCall (.resolve "M") "N" none)) ==
  selects (childOfInContext (Algorithm.withParent (some (farLevel [mN 5])) (mN 5).alg) (nK 5) EvalCtx.empty)
/- A path to a member that `M` does not have: the member step reports its own refusal. -/
#guard walk (wiredR [mN 4] [] (.dotCall (.resolve "M") "Missing" none)) ==
  refuses (Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName (.dotCall (.resolve "M") "Missing" none))))
/- A run of references: `R = S` selects `S = M`, and the walk goes on to that reference's own head. -/
#guard walk (wiredR [mA 1] [privateProp "S" (.alias none [] [] (.resolve "M"))] (.resolve "S")) ==
  selects (Algorithm.withParent (some (farLevel [mA 1])) (mA 1).alg)

/-! ## 2. The public runs of HP-33c and HP-33l…o, both declaration orders, each declaration alone -/

/-- The innermost error of a failure. -/
def innermost : Error → Error
  | .withContext _ inner => innermost inner
  | e => e

/-- The run fails with `duplicateProperty name` as its innermost error. -/
def refusesDuplicate (name : Ident) : Except Error Result → Bool
  | .error e => match innermost e with
    | .duplicateProperty n => n == name
    | _ => false
  | .ok _ => false

/-- The run returns the number `k`. -/
def returns (k : Int) : Except Error Result → Bool
  | .ok r => r == .atom k
  | .error _ => false

/-- HP-33c, verbatim from `CoreTests/HostParentDifferential.lean` (generated): `Mid = { Lib / Lib / A = Lib /
    Leaf = { open A / P } / 0 }` / `Mid.Leaf`. -/
def hp_33c : Expr :=
  (.algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num 1])] []), privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num 2])] []), privateProp "A" (.alias none [] [] (.resolve "Lib")), privateProp "Leaf" (alg [] [.resolve "A"] [] [.resolve "P"])] [.num 0])] [(.dotCall (.resolve "Mid") "Leaf" none)]))

/-- HP-33l, verbatim: `R = M` over a pre-wired host level declaring `M` twice; the block opens `R`. -/
def hp_33l : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1])] []), privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] (.resolve "M"))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))

/-- HP-33m, verbatim: the member-path reference `R = M.N` over the same kind of level. -/
def hp_33m : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] []), privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 5])] [])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] ((.dotCall (.resolve "M") "N" none)))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))

/-- HP-33n, verbatim: an `M` declared beside `R = M` answers its head, over a farther level declaring `M`
    twice (admission refuses the farther level). -/
def hp_33n : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 1])] []), privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 2])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "M" (alg [] [] [publicProp "A" (alg [] [] [] [.num 3])] []), privateProp "R" (.alias none [] [] (.resolve "M"))] [] [] none (some (.host 1)))) (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] [])))] [] [.resolve "Run"]))

/-- HP-33o, verbatim: the dotted open target `R.N`, whose receiver `R = M` walks on to `M`. -/
def hp_33o : Expr :=
  (.algorithmExpr (alg [] [(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] [privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 4])] [])] []), privateProp "M" (alg [] [] [publicProp "N" (alg [] [] [publicProp "K" (alg [] [] [] [.num 5])] [])] [])] [] [] none (some (.host 0)))) [] [] [privateProp "R" (.alias none [] [] (.resolve "M"))] [] [] none (some (.host 1)))) (alg [] [(.dotCall (.resolve "R") "N" none)] [publicProp "Run" (alg [] [] [] [.resolve "K"])] [])))] [] [.resolve "Run"]))

/-- The shape of HP-33l (`near = []`) and HP-33n (`near = [mA 3]`) with `ms` as the farther level's
    declarations of `M`. -/
def openR (ms near : List PropDef) : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr (Algorithm.withParent (some (nearLevel ms near (.resolve "M")))
    (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "A"])] []))] [] [.resolve "Run"])

/-- The shape of HP-33m. -/
def openRPath (ms : List PropDef) : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr (Algorithm.withParent (some (nearLevel ms [] (.dotCall (.resolve "M") "N" none)))
    (alg [] [.resolve "R"] [publicProp "Run" (alg [] [] [] [.resolve "K"])] []))] [] [.resolve "Run"])

/-- The shape of HP-33o. -/
def openRDotted (ms : List PropDef) : Expr :=
  .algorithmExpr (alg [] [.algorithmExpr (Algorithm.withParent (some (nearLevel ms [] (.resolve "M")))
    (alg [] [.dotCall (.resolve "R") "N" none] [publicProp "Run" (alg [] [] [] [.resolve "K"])] []))] [] [.resolve "Run"])

/-- A declaration of `Lib` whose public member `P` is `k`, as in HP-33c. -/
def libP (k : Int) : PropDef := privateProp "Lib" (alg [] [] [publicProp "P" (alg [] [] [] [.num k])] [])

/-- The shape of HP-33c. -/
def midLeaf (libs : List PropDef) : Expr :=
  .algorithmExpr (alg [] [] [privateProp "Mid" (alg [] [] (libs ++ [privateProp "A" (.alias none [] [] (.resolve "Lib")),
    privateProp "Leaf" (alg [] [.resolve "A"] [] [.resolve "P"])]) [.num 0])] [.dotCall (.resolve "Mid") "Leaf" none])

/- The shapes rebuild the corpus cases exactly. -/
#guard reprStr (midLeaf [libP 1, libP 2]) == reprStr hp_33c
#guard reprStr (openR [mA 1, mA 2] []) == reprStr hp_33l
#guard reprStr (openRPath [mN 4, mN 5]) == reprStr hp_33m
#guard reprStr (openR [mA 1, mA 2] [mA 3]) == reprStr hp_33n
#guard reprStr (openRDotted [mN 4, mN 5]) == reprStr hp_33o

/- The corpus cases: admission refuses each, naming the name its level declares twice. -/
#guard refusesDuplicate "Lib" (runResult hp_33c)
#guard refusesDuplicate "M" (runResult hp_33l)
#guard refusesDuplicate "M" (runResult hp_33m)
#guard refusesDuplicate "M" (runResult hp_33n)
#guard refusesDuplicate "M" (runResult hp_33o)
/- The other declaration order is refused the same way. -/
#guard refusesDuplicate "Lib" (runResult (midLeaf [libP 2, libP 1]))
#guard refusesDuplicate "M" (runResult (openR [mA 2, mA 1] []))
#guard refusesDuplicate "M" (runResult (openRPath [mN 5, mN 4]))
#guard refusesDuplicate "M" (runResult (openR [mA 2, mA 1] [mA 3]))
#guard refusesDuplicate "M" (runResult (openRDotted [mN 5, mN 4]))
/- Each declaration alone is selected: 1 / 2 and 4 / 5; the `M` beside `R` is selected over a farther one: 3. -/
#guard returns 1 (runResult (midLeaf [libP 1])) && returns 2 (runResult (midLeaf [libP 2]))
#guard returns 1 (runResult (openR [mA 1] [])) && returns 2 (runResult (openR [mA 2] []))
#guard returns 3 (runResult (openR [mA 1] [mA 3])) && returns 3 (runResult (openR [mA 2] [mA 3]))
#guard returns 4 (runResult (openRPath [mN 4])) && returns 5 (runResult (openRPath [mN 5]))
#guard returns 4 (runResult (openRDotted [mN 4])) && returns 5 (runResult (openRDotted [mN 5]))

end KatLang.OpenStructureHeadCheck
