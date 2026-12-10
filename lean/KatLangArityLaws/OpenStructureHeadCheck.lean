import KatLangArityLaws.ParentPropertyLookup
import KatLangArityLaws.DuplicateNameAdmission

open KatLang

/-!
# A static reference's head in `openStructure`: one walk gives its selection and its verdict (December 2026)

While `openStructure` reads an `open` target's structure it asks the duplicate verdict of the structural
parent search (`parentPropertyDuplicate?`). A transparent reference whose static target path starts with a
name, `R = M` or `R = M.N`, reports `duplicateProperty M` when the nearest level that declares `M` declares
it more than once. The duplicate name rule (owner decision 2026-12-10, option A-1) refuses at admission
every program in which a level declares a name twice, so no admitted program is expected to meet this verdict;
the walk keeps it, and this module states it. The question can be asked in two ways:

* TWICE, as `openStructure`'s `.resolve` head arm asks it. `lookupLexicalDirect a name` selects the head,
  then `parentPropertyDuplicate? a.asScopeCtx name` judges the nearest declaring level. Both read the walk
  `parentProperty?` from the reference's own level (`lookupLexicalDirect_eq_walk`).
* ONCE (`lookupLexicalDirectNoting`): one lookup reads the reference's own declarations, then its declaring
  chain, and notes whether the level it selects from declares the name more than once. The head step over
  it (`notingHead`) reports `unknownName` when nothing is found, then `duplicateProperty` when the noted
  level declares the name twice, and otherwise walks on from the selection.

`openStructureWith head` is `openStructure` with its head step as a parameter; every other step is verbatim.
RESULT: the two head steps are one function (`leanHead_eq_notingHead`), so `openStructure` is the walk over
the noting head step (`openStructure_eq_noting`). They agree on outcome, error payload, selected provider,
exit state and admissions, for every fuel, context and algorithm.

C# SELECTS AND ASKS NO VERDICT. `Evaluator.LookupLexicalDirect(reference, name, budget)` reads the
reference's own declarations, then its declaring chain (`TryFindParentProperty`), and returns the nearest
declaring level's first declaration of the name; `OpenStructure` (for a member path's head) and
`FollowOpenNameRun` (for a run of bare-name references) report `UnknownName` when nothing is found and
otherwise walk on from the selection. That is `notingHead` wherever the nearest declaring level declares
the name once (`notingHead_of_unique`) or no level declares it (`notingHead_of_none`); admission leaves no
other case in an admitted program's own levels.

THE HEAD'S CONTEXT AND DOMAIN. The head step runs on a transparent reference (`.alias _ _ _ target _ true`)
whose target is a static path (`Expr.staticAliasPath?`) with a name head: the bare name of `R = M` or the
head of the member path `R = M.N`. It runs at every reference the walk reaches: the open target itself,
each reference a selection leads to, and each member step's receiver. The head is judged from the
REFERENCE's own level, its own declarations first and then the chain it is declared in. It never reads the
call stack or the context: an open target's head, by contrast, is judged from the call stack's head in
context (`openTargetHeadDuplicate?`, `KatLangArityLaws/OpenTargetHeadPrecheck.lean`). The head has exactly
one of three outcomes (`notingHead_of_none`, `notingHead_of_duplicate`, `notingHead_of_unique`):

* no level declares the name: `unknownName`;
* the nearest declaring level declares it more than once: `duplicateProperty`, whichever declaration comes
  first;
* the nearest declaring level declares it once: the head SELECTS that declaration, wired under that level.

A refused head is the walk's first refusal. No member step, later reference or admission runs after it
(`openStructure_head_refused`).

THE BOUNDARY.

* The theorem compares two Lean computations. That C# computes `notingHead`'s selection in `OpenStructure`
  and its name runs is a source reading. HP-33c and the pre-wired host cases HP-33l…o hold a level that
  declares the head twice, so both engines refuse them at admission, where the differential corpus compares
  them. The guards below run them in Lean under the rule and, behind the admission as it stood before the
  rule (`DuplicateNameAdmission.duplicateAdmittingRunResultM`), on the walk itself, which refuses HP-33c,
  HP-33l, HP-33m and HP-33o and selects in HP-33n; with both declaration orders and with each declaration
  alone.
* Only the head is compared here. A member step of the path (`openNavigateWith`) asks its receiver's own
  verdict (`memberDuplicate?`, ledger E-39), which `KatLangArityLaws/OpenStepDuplicateRefusal.lean` states.
* C#'s name-run memo (`ReadOpenNameRunEnd`), its chase (`OpenStructureChase`, which detects a cycle by the
  references it visits) and its budget checks have no counterpart here. Lean bounds the walk by fuel
  (`openStructureFuel`) instead. In C# a refused run remembers nothing, so the memo cannot replay a
  selection the refusal withholds. That too is a source reading.
-/

namespace KatLang.OpenStructureHeadCheck

/-! ## 1. The head step, as Lean asks it and as C# asks it -/

/-- `openStructure`'s head step for a name head, verbatim: the direct lookup from the reference, then the
    duplicate verdict of the walk from the reference's own level. -/
def leanHead (a : Algorithm) (name : Ident) : EvalM Algorithm :=
  match lookupLexicalDirect a name with
  | some found =>
      match parentPropertyDuplicate? a.asScopeCtx name with
      | some refusal => .error refusal
      | none => pure found
  | none => .error (Error.unknownName name)

/-- The direct lookup that also notes a repeat. First the reference's own declarations: the first
    declaration of the name, and whether there is another, wired under the reference (`childOf`). Otherwise
    its declaring chain: the nearest level that declares the name, its first declaration there wired under
    that level, and whether that level declares the name again. Its first component is C#'s
    `LookupLexicalDirect(alg, name, budget)` (`LookupPropBinding` over the reference's own declarations,
    then `LookupInParentsDirect` over `TryFindParentProperty`). -/
def lookupLexicalDirectNoting (a : Algorithm) (name : Ident) : Option (Algorithm × Bool) :=
  match Algorithm.lookupProp a name with
  | some child => some (Algorithm.childOf a child, declaresMoreThanOnce (Algorithm.props a) name)
  | none =>
    match Algorithm.parent a with
    | some sc => (parentProperty? sc name).map fun (level, prop) =>
        (Algorithm.withParent (some level) prop.alg, declaresMoreThanOnce (ScopeCtx.props level) name)
    | none => none

/-- The head step over the noting lookup: an unknown name, then the duplicate refusal noted by the same
    walk, then the selection (C# `OpenStructure`'s name arm and `FollowOpenNameRun`, which make the first
    and the last of the three). -/
def notingHead (a : Algorithm) (name : Ident) : EvalM Algorithm :=
  match lookupLexicalDirectNoting a name with
  | none => .error (Error.unknownName name)
  | some (found, duplicated) => if duplicated then .error (Error.duplicateProperty name) else pure found

/-- The noting lookup is the walk from the reference's own level: its own declarations are the walk's first
    level (`Algorithm.childOf` wires under `asScopeCtx`), and its declaring chain is the rest. -/
theorem lookupLexicalDirectNoting_eq_walk (a : Algorithm) (name : Ident) :
    lookupLexicalDirectNoting a name = (parentProperty? a.asScopeCtx name).map fun (level, prop) =>
      (Algorithm.withParent (some level) prop.alg, declaresMoreThanOnce (ScopeCtx.props level) name) := by
  unfold lookupLexicalDirectNoting
  rw [ParentPropertyLookup.parentProperty?_equation]
  simp only [Algorithm.lookupProp, lookupPropAny, Algorithm.childOf, Algorithm.asScopeCtx, ScopeCtx.props,
    ScopeCtx.parent]
  cases lookupPropDefAny? (Algorithm.props a) name with
  | some prop => rfl
  | none =>
    cases Algorithm.parent a with
    | none => rfl
    | some sc => rfl

/-- The two head steps are one function: the same outcome, error payload and selected member, for every
    reference and name. -/
theorem leanHead_eq_notingHead (a : Algorithm) (name : Ident) : leanHead a name = notingHead a name := by
  unfold leanHead notingHead
  rw [lookupLexicalDirectNoting_eq_walk, ParentPropertyLookup.lookupLexicalDirect_eq_walk]
  unfold lookupInParentsDirect parentPropertyDuplicate?
  cases parentProperty? a.asScopeCtx name with
  | none => rfl
  | some p =>
    obtain ⟨level, prop⟩ := p
    simp only [Option.map]
    cases declaresMoreThanOnce (ScopeCtx.props level) name <;> rfl

/-- No level of the reference's walk declares the name: `unknownName`. -/
theorem notingHead_of_none {a : Algorithm} {name : Ident} (h : parentProperty? a.asScopeCtx name = none) :
    notingHead a name = .error (Error.unknownName name) := by
  unfold notingHead
  rw [lookupLexicalDirectNoting_eq_walk, h]
  rfl

/-- The nearest declaring level declares the name more than once: `duplicateProperty`, whichever
    declaration comes first. -/
theorem notingHead_of_duplicate {a : Algorithm} {name : Ident} {level : ScopeCtx} {prop : PropDef}
    (h : parentProperty? a.asScopeCtx name = some (level, prop))
    (hd : declaresMoreThanOnce (ScopeCtx.props level) name = true) :
    notingHead a name = .error (Error.duplicateProperty name) := by
  unfold notingHead
  rw [lookupLexicalDirectNoting_eq_walk, h]
  simp only [Option.map, hd]
  rfl

/-- The nearest declaring level declares the name once: the head selects that declaration, wired under
    that level. -/
theorem notingHead_of_unique {a : Algorithm} {name : Ident} {level : ScopeCtx} {prop : PropDef}
    (h : parentProperty? a.asScopeCtx name = some (level, prop))
    (hd : declaresMoreThanOnce (ScopeCtx.props level) name = false) :
    notingHead a name = pure (Algorithm.withParent (some level) prop.alg) := by
  unfold notingHead
  rw [lookupLexicalDirectNoting_eq_walk, h]
  simp only [Option.map, hd]
  rfl

/-! ## 2. `openStructure` over a head step -/

/-- `openStructure` with its static reference head step given as `head`; every other step is
    `openStructure`'s, verbatim. -/
def openStructureWith (head : Algorithm → Ident → EvalM Algorithm) :
    Nat → EvalCtx → Algorithm → EvalM (Algorithm × List OpenAdmission)
  | 0, _, a =>
      match a with
      | .alias _ _ _ _ _ true => .error (Error.illegalInEval aliasCycleMessage)
      | _ => pure (a, [])
  | Nat.succ fuel, ctx, a =>
      match a with
      | .alias _ _ _ target _ true =>
          match Expr.staticAliasPath? target with
          | none => pure (a, [])
          | some (h, steps) => do
              let notStatic : Error := Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName target))
              let start <- match h with
                | .resolve name => head a name
                | .algorithmExpr block => pure (childOfInContext a block ctx)
                | _ => .error notStatic
              match <- openNavigateWith (fun value => openStructureWith head fuel ctx value) ctx notStatic start (openExprName h) steps with
              | (none, walked) => pure (a, walked)
              | (some value, walked) => do
                  let (provider, later) <- openStructureWith head fuel ctx value
                  pure (provider, walked ++ later)
      | _ => pure (a, [])

/-- `openStructure` IS `openStructureWith` over its own head step. -/
theorem openStructure_eq_with (fuel : Nat) :
    ∀ ctx a, openStructure fuel ctx a = openStructureWith leanHead fuel ctx a := by
  induction fuel with
  | zero => intro ctx a; rfl
  | succ n ih =>
    intro ctx a
    have ih' : openStructure n = openStructureWith leanHead n := funext fun ctx => funext fun a => ih ctx a
    cases a with
    | alias p1 p2 p3 target p5 b =>
      cases b with
      | false => rfl
      | true =>
        simp only [openStructure, openStructureWith, ih']
        cases Expr.staticAliasPath? target with
        | none => rfl
        | some hs =>
          obtain ⟨h, steps⟩ := hs
          dsimp only
          cases h with
          | resolve name =>
            dsimp only
            rw [leanHead]
            cases lookupLexicalDirect (Algorithm.alias p1 p2 p3 target p5 true) name with
            | none => rfl
            | some found =>
              dsimp only
              cases parentPropertyDuplicate? (Algorithm.alias p1 p2 p3 target p5 true).asScopeCtx name <;> rfl
          | _ => rfl
    | _ => rfl

/-- **THE AGREEMENT.** `openStructure` is the walk whose static reference heads are checked by the one
    noting lookup: for every fuel, context and algorithm, the same outcome, error payload, selected
    provider, exit state and admissions. -/
theorem openStructure_eq_noting (fuel : Nat) (ctx : EvalCtx) (a : Algorithm) :
    openStructure fuel ctx a = openStructureWith notingHead fuel ctx a := by
  have h : leanHead = notingHead := funext fun a => funext fun name => leanHead_eq_notingHead a name
  rw [openStructure_eq_with, h]

/-- **THE FIRST REFUSAL.** A reference whose name head is refused ends the walk with that refusal: no
    member step of its path, no later reference and no admission runs. -/
theorem openStructure_head_refused {fuel : Nat} {ctx : EvalCtx} {p : Option ScopeCtx} {o : List Expr}
    {pr : List PropDef} {target : Expr} {d : Option PropertyIdentity} {name : Ident} {steps : List Ident}
    {e : Error} (hpath : Expr.staticAliasPath? target = some (.resolve name, steps))
    (hhead : notingHead (.alias p o pr target d true) name = .error e) :
    openStructure (Nat.succ fuel) ctx (.alias p o pr target d true) = .error e := by
  rw [openStructure_eq_noting]
  simp only [openStructureWith, hpath]
  rw [hhead]
  rfl

/-! ## 3. Guards: the head step on a reference wired as the direct lookup returns it -/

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

/-- The walk from `a` in both forms, with the evaluator's fuel for it, as one string. -/
def walk (head : Algorithm → Ident → EvalM Algorithm) (a : Algorithm) : String :=
  match runEvalM (openStructureWith head (openStructureFuel a) EvalCtx.empty a) with
  | .ok (provider, admissions) => s!"ok {reprStr provider} admissions={admissions.length}"
  | .error e => s!"err {reprStr e}"

/-- The evaluator's own walk from `a`. -/
def lean (a : Algorithm) : String :=
  match runEvalM (openStructure (openStructureFuel a) EvalCtx.empty a) with
  | .ok (provider, admissions) => s!"ok {reprStr provider} admissions={admissions.length}"
  | .error e => s!"err {reprStr e}"

/-- The walk selects `provider` and admits nothing. -/
def selects (provider : Algorithm) : String := s!"ok {reprStr provider} admissions=0"

/-- The walk is refused with `e`. -/
def refuses (e : Error) : String := s!"err {reprStr e}"

/- Each fixture: the evaluator's walk, the walk over each head step, and the expected outcome. -/
def agrees (a : Algorithm) (expected : String) : Bool :=
  lean a == expected && walk leanHead a == expected && walk notingHead a == expected

/- A unique head SELECTS its declaration, wired under the level that declares it: either one alone. -/
#guard agrees (wiredR [mA 1] [] (.resolve "M")) (selects (Algorithm.withParent (some (farLevel [mA 1])) (mA 1).alg))
#guard agrees (wiredR [mA 2] [] (.resolve "M")) (selects (Algorithm.withParent (some (farLevel [mA 2])) (mA 2).alg))
/- HP-33l's reference: `M` declared twice is refused, in both declaration orders. -/
#guard agrees (wiredR [mA 1, mA 2] [] (.resolve "M")) (refuses (Error.duplicateProperty "M"))
#guard agrees (wiredR [mA 2, mA 1] [] (.resolve "M")) (refuses (Error.duplicateProperty "M"))
/- Without the verdict the lookup would select the FIRST declaration, which differs between the orders. -/
#guard reprStr (lookupLexicalDirect (wiredR [mA 1, mA 2] [] (.resolve "M")) "M")
  == reprStr (some (Algorithm.withParent (some (farLevel [mA 1, mA 2])) (mA 1).alg))
#guard reprStr (lookupLexicalDirect (wiredR [mA 2, mA 1] [] (.resolve "M")) "M")
  == reprStr (some (Algorithm.withParent (some (farLevel [mA 2, mA 1])) (mA 2).alg))
/- HP-33n's reference: a unique `M` declared beside `R` shadows the farther duplicate and is selected. -/
#guard agrees (wiredR [mA 1, mA 2] [mA 3] (.resolve "M"))
  (selects (Algorithm.withParent (some (nearLevel [mA 1, mA 2] [mA 3] (.resolve "M"))) (mA 3).alg))
#guard agrees (wiredR [mA 2, mA 1] [mA 3] (.resolve "M"))
  (selects (Algorithm.withParent (some (nearLevel [mA 2, mA 1] [mA 3] (.resolve "M"))) (mA 3).alg))
/- A duplicate of another name in the declaring level refuses nothing. -/
#guard agrees (wiredR [privateProp "W" (alg [] [] [] [.num 1]), mA 5, privateProp "W" (alg [] [] [] [.num 2])] [] (.resolve "M"))
  (selects (Algorithm.withParent (some (farLevel [privateProp "W" (alg [] [] [] [.num 1]), mA 5, privateProp "W" (alg [] [] [] [.num 2])])) (mA 5).alg))
/- The reference's own declarations are its walk's first level (only a host-built reference has them): a
   duplicate there is refused, and a unique one shadows the chain's duplicate. -/
#guard agrees (Algorithm.withParent (some (farLevel [])) (.alias none [] [mA 1, mA 2] (.resolve "M")))
  (refuses (Error.duplicateProperty "M"))
#guard agrees (Algorithm.withParent (some (farLevel [mA 1, mA 2])) (.alias none [] [mA 7] (.resolve "M")))
  (selects (Algorithm.childOf (Algorithm.withParent (some (farLevel [mA 1, mA 2])) (.alias none [] [mA 7] (.resolve "M"))) (mA 7).alg))
/- An unknown head: `unknownName`. -/
#guard agrees (wiredR [mA 1, mA 2] [] (.resolve "Q")) (refuses (Error.unknownName "Q"))
/- HP-33m's reference `R = M.N`: the duplicated head is refused before the member step, in both orders;
   with `M` unique the member step runs and the walk selects that `M`'s `N`. -/
#guard agrees (wiredR [mN 4, mN 5] [] (.dotCall (.resolve "M") "N" none)) (refuses (Error.duplicateProperty "M"))
#guard agrees (wiredR [mN 5, mN 4] [] (.dotCall (.resolve "M") "N" none)) (refuses (Error.duplicateProperty "M"))
#guard agrees (wiredR [mN 4] [] (.dotCall (.resolve "M") "N" none))
  (selects (childOfInContext (Algorithm.withParent (some (farLevel [mN 4])) (mN 4).alg) (nK 4) EvalCtx.empty))
#guard agrees (wiredR [mN 5] [] (.dotCall (.resolve "M") "N" none))
  (selects (childOfInContext (Algorithm.withParent (some (farLevel [mN 5])) (mN 5).alg) (nK 5) EvalCtx.empty))
/- The first refusal: with `M` duplicated, a path to a member that no declaration of `M` has still reports
   the duplicate, in both orders; with `M` unique the member step reports its own refusal. -/
#guard agrees (wiredR [mN 4, mN 5] [] (.dotCall (.resolve "M") "Missing" none)) (refuses (Error.duplicateProperty "M"))
#guard agrees (wiredR [mN 5, mN 4] [] (.dotCall (.resolve "M") "Missing" none)) (refuses (Error.duplicateProperty "M"))
#guard agrees (wiredR [mN 4] [] (.dotCall (.resolve "M") "Missing" none))
  (refuses (Error.illegalInEval (aliasTargetNotStaticPathMessage (openExprName (.dotCall (.resolve "M") "Missing" none)))))
/- A run of references: `R = S` selects the unique `S = M`, whose own head `M` is the duplicate. The walk
   reports it at that later reference. -/
#guard agrees (wiredR [mA 1, mA 2] [privateProp "S" (.alias none [] [] (.resolve "M"))] (.resolve "S"))
  (refuses (Error.duplicateProperty "M"))

/-! ## 4. Guards: the public runs of HP-33c and HP-33l…o, both declaration orders, each declaration alone -/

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
    twice (the walk selects it, 3; admission refuses the farther level). -/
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

/-- The public run behind the admission as it stood before the duplicate name rule: the walk's own outcome. -/
def formerRunResult (e : Expr) : Except Error Result :=
  match (DuplicateNameAdmission.duplicateAdmittingRunResultM e).run EvalState.empty with
  | .ok (r, _) => .ok r
  | .error err => .error err

/- The corpus cases under the rule: admission refuses each, naming the name its level declares twice. -/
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
/- Behind the former admission the WALK decides: the exact refusal at the head, and HP-33n's selection. -/
#guard refusesDuplicate "Lib" (formerRunResult hp_33c)
#guard refusesDuplicate "M" (formerRunResult hp_33l)
#guard refusesDuplicate "M" (formerRunResult hp_33m)
#guard returns 3 (formerRunResult hp_33n)
#guard refusesDuplicate "M" (formerRunResult hp_33o)
/- The other declaration order is refused the same way by the walk, and HP-33n's selection is unchanged. -/
#guard refusesDuplicate "Lib" (formerRunResult (midLeaf [libP 2, libP 1]))
#guard refusesDuplicate "M" (formerRunResult (openR [mA 2, mA 1] []))
#guard refusesDuplicate "M" (formerRunResult (openRPath [mN 5, mN 4]))
#guard returns 3 (formerRunResult (openR [mA 2, mA 1] [mA 3]))
#guard refusesDuplicate "M" (formerRunResult (openRDotted [mN 5, mN 4]))
/- Each declaration alone is selected: 1 / 2 and 4 / 5. -/
#guard returns 1 (runResult (midLeaf [libP 1])) && returns 2 (runResult (midLeaf [libP 2]))
#guard returns 1 (runResult (openR [mA 1] [])) && returns 2 (runResult (openR [mA 2] []))
#guard returns 4 (runResult (openRPath [mN 4])) && returns 5 (runResult (openRPath [mN 5]))
#guard returns 4 (runResult (openRDotted [mN 4])) && returns 5 (runResult (openRDotted [mN 5]))

/-! ## 5. Axioms -/

/-- info: 'KatLang.OpenStructureHeadCheck.openStructure_eq_noting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms openStructure_eq_noting

/-- info: 'KatLang.OpenStructureHeadCheck.openStructure_head_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms openStructure_head_refused

end KatLang.OpenStructureHeadCheck
