import Relations.Fragment
import LanguageSpecCases

/-!
M2 observations and proof obligations. These propositions are specifications,
not evidence. The public theorems instantiating them live under Proofs.
-/

namespace RustM2

open Aeneas.Std
open katlang_kernel

def atomExpr : syntax.Literal → KatLang.Expr
  | .Boolean b => .boolLiteral b
  | .Empty => .emptySequence

def termExpr (text : Text) : syntax.Term → KatLang.Expr
  | .Literal v => atomExpr v
  | .Reference s => .param (ident text s)
  | .Nullary s => .call (.resolve (ident text s)) []

def slotExpr (text : Text) (a : syntax.Argument) : KatLang.Expr :=
  let e := termExpr text a.expression.term
  if a.spread then .sequenceSpread e else e

def param (text : Text) (p : syntax.Parameter) : KatLang.CallableParameter :=
  ⟨ident text p.name, if p.collecting then .collecting else .normal⟩

def patterns (text : Text) (ps : List syntax.Parameter) : List KatLang.NeedPattern :=
  ps.map fun p => .bind (ident text p.name) p.collecting

/-- Each root has one row. All its names denote a property or a closed
parameter, so the complete root input fact is [[]]. -/
def root (text : Text) : syntax.Worksheet → KatLang.Expr
  | .Literal lit => .algorithmExpr (KatLang.alg [] [] [] [atomExpr lit])
  | .Application a =>
      let proc := KatLang.algWithParameters (a.parameters.val.map (param text)) [] []
        [termExpr text a.body.term]
      let row := KatLang.call (.resolve (ident text a.callee)) (a.arguments.val.map (slotExpr text))
      .algorithmExpr (KatLang.alg [] [] [KatLang.privateProp (ident text a.name) proc] [row])

/-- The pinned corpus's actual counted observer on a single input-free row.
The plain observation below independently requires runResultM itself. -/
def countedRoot (e : KatLang.Expr) : KatLang.EvalM KatLang.CountedResult :=
  LanguageSpecCases.runCountedM e [[]]

def item : evaluation.Item → KatLang.Result
  | .Boolean b => .bool b
  | .EmptySequence => .sequenceValue []
  | .EmptyList => .listValue []

def value : evaluation.Value → KatLang.Result
  | .Single v => item v
  | .List vs => .listValue (vs.val.map item)

def callName (text : Text) : syntax.Worksheet → String
  | .Literal _ => ""
  | .Application a => ident text a.name

def arity (n : String) (a : evaluation.Arity) : KatLang.Error :=
  let frame := KatLang.CtxMsg.call (.resolve n)
  let err := KatLang.Error.arityMismatch a.minimum.val a.actual.val
  .withContext frame (match a.level with
    | .Root => err
    | .Nested => .withContext frame err)

def published (n : String) (r : evaluation.Report) : List (String × KatLang.Result) :=
  r.state.publication.toList.map fun v => (n, item v)

def cache (s : KatLang.EvalState) : List (String × KatLang.Result) :=
  s.zeroArgPropertyCache.map fun entry => (entry.1.propertyName, entry.2.1)

def MatchesHead (text : Text) (w : syntax.Worksheet) (r : evaluation.Report) : Prop :=
  match w, r.procedure with
  | .Literal _, none => True
  | .Application a, some head =>
      head.name = a.name ∧ head.parameters.val = a.parameters.val ∧
      head.collecting = decide (0 < collectors a.parameters.val) ∧
      head.tags.val = (patterns text a.parameters.val).map RustBinder.classify
  | _, _ => False

/-- A successful leaf spread contributes exactly one position iff its
value is Boolean. A successful zero-argument call can only be a constant
or the empty collector. -/
def contributes (body : syntax.Term) (arg : syntax.Argument) : Bool :=
  if !arg.spread then true else
    match arg.expression.term with
    | .Literal (.Boolean _) => true
    | .Nullary _ => match body with
      | .Literal (.Boolean _) => true
      | _ => false
    | _ => false

def isCall (arg : syntax.Argument) : Bool :=
  match arg.expression.term with
  | .Nullary _ => true
  | _ => false

abbrev ArgsList := List syntax.Argument

/-- Only one row can observe a binding. Index its *name* in the signature,
then use the live binder's selection, including both fixed suffix positions. -/
def requests (text : Text) (a : syntax.Application) (supply : ArgsList) : ArgsList :=
  match a.body.term with
  | .Reference id =>
      let i := (names text a.parameters.val).idxOf (ident text id)
      let src := (KatLang.needLevelSources (patterns text a.parameters.val) supply)[i]?
      (src.toList.flatMap KatLang.NeedSource.items).filter (fun arg => !arg.spread)
  | _ => []

def firstBad (zero : Bool) (xs : ArgsList) : Option syntax.Argument :=
  if zero then none else xs.find? isCall

def attempted (zero : Bool) (xs : ArgsList) : ArgsList :=
  if zero then xs else xs.takeWhile (fun arg => !isCall arg) ++ (xs.find? isCall).toList

def visits (phase : Usize → evaluation.Event) (zero : Bool) (xs : ArgsList) :
    List evaluation.Event :=
  (attempted zero xs).flatMap fun arg =>
    let i := arg.expression.span.start
    phase i :: (if zero && isCall arg then [.Body i] else [])

/-- View ordinary VALUE completions in allocation order. Collector and ready
cells are not suspended expressions. Failures are retained completions too. -/
def completed (s : KatLang.EvalState) : List KatLang.Expr :=
  s.needs.toList.filterMap fun c =>
    match c.suspension, c.state with
    | .expression e _ _, .completed _ => some e
    | _, _ => none

def Traced (text : Text) (r : evaluation.Report) (s : KatLang.EvalState)
    (events : List evaluation.Event) (ordinary : ArgsList) : Prop :=
  r.state.events.val = events ∧
  (ordinary.map (fun arg => arg.expression.span.start)).Nodup ∧
  completed s = ordinary.map (fun arg => termExpr text arg.expression.term)

def nestedAt (r : evaluation.Report) (arg : syntax.Argument) : Prop :=
  ∃ err, r.answer = .ArityMismatch err ∧ err.level = .Nested ∧
    err.site = arg.expression.span ∧ err.actual.val = 0

/-- Specify the complete trace from the written slots and the *selected*
supply, independently of any Rust result. No VALUE demand or outer body
entry can precede a failed formation or a rejected ordinary gate. -/
def Trace (text : Text) (w : syntax.Worksheet) (r : evaluation.Report)
    (s : KatLang.EvalState) : Prop :=
  match w with
  | .Literal _ => Traced text r s [] []
  | .Application a =>
      let ps := patterns text a.parameters.val
      let zero := KatLang.needAcceptsCardinality ps 0
      let spreads := a.arguments.val.filter (·.spread)
      let opens := visits evaluation.Event.Spread zero spreads
      match firstBad zero spreads with
      | some bad => Traced text r s opens [] ∧ nestedAt r bad
      | none =>
          let supply := a.arguments.val.filter (contributes a.body.term)
          if KatLang.needAcceptsCardinality ps supply.length then
            let wants := requests text a supply
            Traced text r s (opens ++ .Body a.site.start :: visits evaluation.Event.Demand zero wants)
              (attempted zero wants) ∧
            match firstBad zero wants with
            | some bad => nestedAt r bad
            | none => ∃ v k, r.answer = .Value v k
          else
            Traced text r s opens [] ∧ ∃ err, r.answer = .ArityMismatch err ∧
              err.level = .Root ∧ err.site = a.site ∧ err.actual.val = supply.length

/-- The state is observed on failure as well as success. Both public
observations must complete, with the same full exit state. -/
def Live (text : Text) (w : syntax.Worksheet) (r : evaluation.Report) : Prop :=
  let n := callName text w
  let e := root text w
  MatchesHead text w r ∧ ∃ s : KatLang.EvalState,
    cache s = published n r ∧ s.tickCounter = 0 ∧ s.activeZeroArgProperties = [] ∧
    Trace text w r s ∧
    match r.answer with
    | .Value v k =>
        k.val = 1 ∧
        (KatLang.runResultM e [[]]).runState .empty = (.ok (value v),s) ∧
        (countedRoot e).runState .empty = (.ok (value v,k.val),s)
    | .ArityMismatch a =>
        (KatLang.runResultM e [[]]).runState .empty = (.error (arity n a),s) ∧
        (countedRoot e).runState .empty = (.error (arity n a),s)
    | .Malformed _ => False

def Refusal (d : elaboration.Diagnostic) (r : evaluation.Report) : Prop :=
  r.answer = .Malformed d ∧ r.procedure = none ∧ r.state.publication = none ∧
    r.state.events.val = []

/-! M3 measured the projection of the raw document. M4 has an additional
barrier between that projection and the execution it describes. These
relations expose the individual production calls used by the earlier
claims. They make no judgement about the intervening source passes. The
handoff theorems relate the two observations on the integrated entry. -/

abbrev ReportResult := core.result.Result evaluation.Report source.Limit
abbrev ProgramResult := core.result.Result elaboration.Program source.Limit

/-- All constructors carry the actual call results. Successful projection
of an application is distinct from successful preparation of a procedure. -/
inductive FragmentPlan (t : Text) (d : raw.Document) : ProgramResult → Prop where
  | outside {l} : syntax.project d = .ok (.Err l) → FragmentPlan t d (.Err l)
  | literal {v} : syntax.project d = .ok (.Ok (.Literal v)) →
    FragmentPlan t d (.Ok (.Literal v))
  | call {a result} : syntax.project d = .ok (.Ok (.Application a)) →
    elaboration.application t a = .ok result → FragmentPlan t d result

/-- Logical comparison with the historical projection. The compact error
report is a record of no execution. It does not construct an evaluator. -/
inductive Projected (t : Text) : ReportResult → Prop where
  | diagnosed {d issue} : parser.parse t lexer.MAX_NOTICES .Native = .ok d →
    0 < d.diagnostics.errors.val → elaboration.refusal d = .ok issue →
    Projected t (.Ok ⟨none,⟨none,alloc.vec.Vec.new evaluation.Event⟩,.Malformed issue⟩)
  | large {d} : parser.parse t lexer.MAX_NOTICES .Native = .ok d →
    d.diagnostics.errors.val = 0 → 4096 < t.val.length → Projected t (.Err .Length)
  | outside {d l} : parser.parse t lexer.MAX_NOTICES .Native = .ok d →
    d.diagnostics.errors.val = 0 → t.val.length ≤ 4096 →
    FragmentPlan t d (.Err l) → Projected t (.Err l)
  | ran {d program result} : parser.parse t lexer.MAX_NOTICES .Native = .ok d →
    d.diagnostics.errors.val = 0 → t.val.length ≤ 4096 →
    FragmentPlan t d (.Ok program) → evaluation.execute program = .ok result →
    Projected t result

/-- An M2 source within the raw projection preserves execution observations,
including the exact supply and demand trace. -/
def SourceObservation : Prop :=
  ∀ (text : Text) (p : Parsed), Input text p →
    ∃ r, Projected text (.Ok r) ∧
      match issueFor p with
      | some d => Refusal d r
      | none => Live text p.worksheet r

/-- The historical outside-domain dichotomy, separately refuted. -/
def ExactDomain : Prop :=
  ∀ text : Text,
    (∃ limit, Projected text (.Err limit) ∧ limit ≠ .Invariant) ∨
    (∃ report p, Projected text (.Ok report) ∧ Input text p)

def InvalidLayout : Prop :=
  ∀ (head : elaboration.Procedure) (ps : List KatLang.NeedPattern) (cells : Slice evaluation.Cell)
    (site : Span) (level : evaluation.CallLevel), head.tags.val = ps.map RustBinder.classify →
    ¬ RustBinder.Valid ps → evaluation.enter head cells site level = .ok (.Err .InvalidLayout)

/-- Positional reads of actual cell identities. Empty ranges are not cells. -/
def selected : evaluation.Selection → KatLang.NeedSource evaluation.Cell → Prop
  | .One c, .cell c' => c = c'
  | .Many cs, .collector cs' => cs.val = cs'
  | _, _ => False

def SupplyBinding : Prop :=
  ∀ (head : elaboration.Procedure) (ps : List KatLang.NeedPattern) (cells : Slice evaluation.Cell)
    (site : Span) (level : evaluation.CallLevel),
    head.tags.val = ps.map RustBinder.classify → RustBinder.Valid ps →
    (∀ i, head.body = .Parameter i → i.val < ps.length) →
    (Slice.len cells).val = cells.val.length ∧
    if KatLang.needAcceptsCardinality ps cells.val.length then
      ∃ choice, evaluation.enter head cells site level = .ok (.Ok choice) ∧
        match head.body with
        | .Constant v => ∃ c, evaluation.literal v = .ok c ∧ choice = .Constant c
        | .Parameter i => ∃ src, (KatLang.needLevelSources ps cells.val)[i.val]? = some src ∧
            selected choice src
    else
      ∃ a : evaluation.Arity, evaluation.enter head cells site level = .ok (.Err (.Arity a)) ∧
        a.minimum.val = KatLang.needMinimumSuppliedSlots ps ∧ a.actual.val = cells.val.length ∧
        a.site = site ∧ a.level = level

def advance (point : Nat × Nat) (u : U16) : Nat × Nat :=
  if u.val = 10 then (point.1 + 1, 1)
  else if u.val = 13 then point else (point.1, point.2 + 1)

def Coordinates : Prop :=
  ∀ (text : Text) (i : Usize), text.val.length ≤ 4096 → i.val ≤ text.val.length →
    ∃ p, source.position text i = .ok (.Ok p) ∧
      (p.line.val,p.column.val) = (text.val.take i.val).foldl advance (1,1)

end RustM2
