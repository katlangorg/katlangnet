import Relations.M4.ContextCost
import Relations.M4.Initial
import Relations.M4.ClosedRows
import Relations.M4.SourceAdmission
import Relations.M4.PendingValidation
import Relations.M4.SourceImage
import Relations.M4.CallerTables
import Relations.M4.ClauseRequest
import Relations.M4.OpenIndex
import Relations.M4.RequiredViews
import Relations.M4.RootObservation
import Relations.Embedding
import Relations.Encoding
import Relations.M4.RowSource
import Relations.M4.Forest
import Relations.M4.DottedRequests
import Relations.M4.SheetFrame
import Relations.M4.Reports

/-! Necessary claims for M4 acceptance. These start at submitted inputs.
They are audited independently of the already proved stage contracts.
A statement in this file is an obligation until a public theorem supplies it.
The obligations are necessary checks. Their coverage, including the semantic
grounds for each rejection, also needs independent review. -/

namespace RustM4.Completion

open Aeneas.Std katlang_kernel

/-- The actual public kernel must admit the padded identity even above
the execution cutoff. A resource stop cannot replace this observation.
Existence of the slice is part of the obligation at each requested size. -/
def PaddedIdentity (n : Nat) (t : RustM3.Units) (out : Delivery) : Prop :=
  let source := RustM2.Encoding.units "Id(a) = a\nId(true)"
  t.val.length = n ∧
    t.val = source ++ List.replicate (n - source.length) 32#u16 ∧
    out.input.admission = some .Admitted ∧
    (if n ≤ 4096 then
      ∃ r, out.execution = some (.Ok r) ∧ r.answer = .Value (.Single (.Boolean true)) 1#usize
    else out.execution = some (.Err .Length))

/-- All source slices, including both sides of the execution cutoff,
syntax failures and subsequent refusals, have an actual production result. -/
def ProductionCoverage : Prop :=
  (∀ t : RustM3.Units, ∃ d out,
      parser.parse t lexer.MAX_NOTICES .Native = .ok d ∧
      RustM3.Spec RustM3.Grammar.language t lexer.MAX_NOTICES .Native d ∧
      katlang_kernel.run t = .ok out ∧
      out.execution ≠ some (.Err .Invariant) ∧ RustM3.Projection.Case t d out) ∧
    ∀ n ∈ [4095, 4096, 4097], ∃ t out,
      katlang_kernel.run t = .ok out ∧ PaddedIdentity n t out

/-- Both branches refer to the public evaluator's kernel call. A successful
historical projection alone cannot establish either branch. -/
def FragmentAgreement : Prop :=
  ∀ (t : RustM2.Text) (p : RustM2.Parsed), RustM2.Input t p →
    ∃ out, katlang_kernel.run t = .ok out ∧ RustM3.Fragment.Image out.input.document p ∧
      match RustM2.issueFor p with
      | some _ => out.input.admission = none ∧ out.execution = none
      | none => out.input.admission = some .Admitted ∧
          ∃ r, out.execution = some (.Ok r) ∧ RustM2.Live t p.worksheet r

/-- A host must get the same selected source result before the first
comparison with its own submitted copy. Admitting the pending source
does not by itself admit a later body. -/
def SelectedBody (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs) : Prop :=
  ∃ answer, materialization.select_clause a body table = .ok answer ∧
    (answer.isSome = true ↔ Clauses.request a body ≠ none) ∧
    (∀ b, answer = some b →
      b.clause = some body ∧ b.document = a.document ∧
      (b.admission.isSome = true → b.modules.published = true) ∧
      (b.admission = some .Admitted →
        b.exposure.complete = true ∧ b.rewrites.complete = true ∧ b.meter.failure = none ∧
        b.reports.errors.val = 0 ∧ b.structural = none ∧ b.provisional = false ∧
        ∀ x ∈ b.modules.deferred.val, x.body ≠ body)) ∧
    (∀ (changes : Slice admission.joining.CopyBlock) host,
      admission.joining.submit a changes = .ok host →
        match answer, Clauses.request a body, host.result with
        | some b, some r, .Admitted =>
          ∃ after, admission.joining.Submitted.join host b body r.«import» = .ok after ∧
            materialization.select_for a body table (some host) = .ok (some (b,some after)) ∧
            (b.admission ≠ some .Admitted → after = host)
        | _, _, _ => materialization.select_for a body table (some host) = .ok none)

/-- The configured operation includes cancellation, missing modules,
provisional bodies and a possible root refusal before syntax. -/
def SourceProgress : Prop :=
  (∀ text keep errors links, Required.SupportCase text keep errors links →
    ∀ (cap : Usize) (profile : reader.Profile), 13 ≤ RustM3.Grammar.ceiling profile →
      ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation,
      ∃ a, t.val = RustM2.Encoding.units text ∧ ops.val = [] ∧
        with_modules t cap profile ops ⟨1073741824#usize,none⟩ none = .ok a ∧
        Required.SupportDecision a keep errors links) ∧
  ∀ (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
      (ops : Slice prelude.Operation) (policy : budget.Policy) (inputs : Option modules.source.Inputs),
    CallerTables.Fits ops inputs →
    ∃ a, with_modules t cap profile ops policy inputs = .ok a ∧
      (Loading.RootRefusal t cap inputs a ∨
        (¬ Loading.Over t inputs ∧ RustM3.Spec RustM3.Grammar.language t cap profile a.document)) ∧
      (a.provisional = true → a.admission = none ∧ deliver t a = .ok ⟨a,none⟩) ∧
      (∀ table, inputs = some table → ∀ body, SelectedBody a body table)

/-- The parser must supply the actual lowering invariants. Even a discarded
copy left in a syntax arena is subject to the storage checks. -/
def ParserStorage : Prop :=
  ∀ (t : RustM3.Units) (cap : Usize) (profile : reader.Profile), ∃ d g,
    parser.parse t cap profile = .ok d ∧ graph.Graph.empty = .ok g ∧
    Lowering.Budget 0#usize g t d ∧
    (d.diagnostics.errors.val = 0 →
      CoreView.SeparateUses (Lowering.baseOf 0#usize g) d.tree d.root)

/-- On the tables retained by resolution, lookup tries the owner chain
before public providers. A structural question is distinct from a
visibility check. The query at full allowance need not be a query the
particular worksheet wrote. -/
def Settled (a : Analysis) : Prop :=
  let g := a.program
  let s := a.scopes
  let f := a.facts
  f.settled = true ∧
  ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.serial.val ≠ 0 →
    ∃ summary, f.summaries.val[i.val]? = some summary ∧
      (summary.providers.val.map (·.key)).Nodup ∧
      ∀ (n : graph.Name), n.val < g.names.words.val.length →
        (∀ space r, «structure».queries.Facts.dot f s space n = .ok r ↔
          Lookup.Dotted f s n space r) ∧
        (∀ (spell : Ownership.Spell), Function.Injective spell →
          ∀ mode allowance, ∃ rs c,
            Ownership.Chain s n (spell n) mode (some i) rs ∧
            «structure».solve.Changes.new allowance = .ok c ∧
            (rs.length * Lookup.scanBound f n ≤ allowance.val →
              ∀ r, (∃ d, «structure».queries.Facts.resolve f g s i n mode c = .ok (r,d)) ↔
                Lookup.Answer g s f n (spell n) rs mode r))

/-- The order, parent links, declarations and signatures for an acquired
program come from its graph. Pending inspection can mark reachability,
module opens and fixed lists. It cannot change who owns a name. -/
def ScopeOrigins (g : graph.Graph) (p : prelude.Prelude) (root : Option graph.Instance)
    (s : scope.Scopes) : Prop :=
  ∃ base math initial entered,
    Ownership.Outer g p base math ∧ Ownership.Initial initial g p base math ∧
    Ownership.namespaces g p base math initial.properties ∧
    initial.inferred.entries.val = [] ∧ Ownership.Directory g initial ∧
    (match root with
    | none => entered = initial
    | some i => ∃ a, g.bodies.val[i.val]? = some a ∧
        Ownership.Prefix g p initial (Ownership.firstTask p i a) entered []) ∧
    s.properties = entered.properties ∧ s.captures = entered.captures ∧
    s.indexed = entered.indexed ∧ s.inferred = entered.inferred ∧
    s.sites = entered.sites ∧ s.order = entered.order ∧ s.regions = entered.regions ∧
    List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) entered.levels.val s.levels.val

/-- Ownership answers on the graph handed to the passes, including lexical
levels shadowing a prelude name. No scope table or chain is supplied. -/
def SourceLookup : Prop :=
  (∀ reversed : Bool, ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation,
    ∃ table : modules.source.Inputs, ∃ left right a,
      t.val = RustM2.Encoding.units "A = load('a')\nB = load('b')\nA.X, B.Y" ∧ ops.val = [] ∧
      Required.Provided left "a" "public X = 1" ∧ Required.Provided right "b" "public Y = 2" ∧
      table.resources.val = (if reversed then [right,left] else [left,right]) ∧
      table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t 1000#usize .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.TwoImports a) ∧
  (∃ t : RustM3.Units, ∃ out, t.val = RustM2.Encoding.units "open Lib\nLib = { public X = 1 }\nA = X + y" ∧
    katlang_kernel.run t = .ok out ∧ Required.Provider out.input) ∧
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
    ∃ d l a, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy inputs = .ok l ∧
      with_modules t cap profile ops policy inputs = .ok a ∧
      SourceImage.Acquired t d profile ops inputs l ∧
      (a.rewrites.complete = true → Settled a ∧
        ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
        Ownership.Directory l.program s ∧ ScopeOrigins l.program l.prelude l.root s ∧
        ∀ spell : Ownership.Spell, Function.Injective spell →
        ∀ (mode : scope.Chain) (i : graph.Instance), i.val < l.program.bodies.val.length →
        ∀ n, ∃ levels rs, Ownership.Parents s spell mode (some i) levels ∧
          Ownership.Chain s n (spell n) mode (some i) rs ∧
          rs.map Ownership.Row.core = levels ∧
          ∀ answer, scope.Scopes.select s i n mode = .ok answer ↔
            Ownership.project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer)

/-- Reconstruct the consumer order from written rows. An alias moves its
one output to the target after detection and rewriting. Check the empty
physical output and trace the target before reconstructing that row.
The eager equation must contain all reads assembled from these uses.
A pending unit additionally imports answers across its boundary. -/
def Survey (s : signature.Selection) (g : graph.Graph) (refs : Roles.References)
    (m : Roles.Inputs) : Prop :=
  ∀ (k : signature.Key) eq, s.system.equations.val[k.val]? = some eq →
    ∃ b l recorded,
      g.bodies.val[eq.owner.val]? = some b ∧
      refs.scopes.levels.val[eq.owner.val]? = some l ∧
      s.system.rows.val[eq.owner.val]? = some recorded ∧
      (b.assignment = none → refs.facts.recovered.entries.val = [] →
        ∃ out xs, Ownership.containsRows g b.output out ∧
        (match b.kind with
         | .Alias target _ _ =>
           out = [] ∧ target.val < g.nodes.val.length ∧
           (∃ (raw : graph.Node) (source detected : overlay.Place),
             l.written.val.filter (fun r => match r.position with
               | .Output _ => true | _ => false) = [⟨raw,eq.owner,.Output 0#usize⟩] ∧
             raw.val < g.nodes.val.length ∧
             refs.map.places.val[raw.val]? = some source ∧
             refs.map.places.val[source.detected.val]? = some detected ∧
             detected.rewritten = target) ∧
           Roles.Uses g refs m eq.owner l [target] l.written.val xs
         | _ => Roles.Uses g refs m eq.owner l out l.written.val xs) ∧
        recorded.val = xs.map Prod.fst ∧
        ∀ pair ∈ xs, ∃ u, s.system.uses.val[pair.1.val]? = some u ∧ u.role = pair.2 ∧
          (∀ e, g.nodes.val[pair.1.val]? = some e → Roles.bare e.term = true →
            u.callee = Roles.callee g refs pair.1)) ∧
      (l.region.val = 0 →
        eq.reads.val = Equations.assemble s.system.signatures.val s.system.uses.val recorded.val [])

/-- Rewrites of written functions and branch bodies receive no equation.
An enclosing inferred parameter can nevertheless let the closed consumer
supply an entire lifting signature. Require its ordered reads and roles on
the actual selection, including the case of zero occurrences. -/
def WrittenSurvey (s : signature.Selection) (g : graph.Graph) (refs : Roles.References)
    (m : Roles.Inputs) : Prop :=
  ∀ (id : graph.Instance) (b : graph.Algorithm) (l : scope.Level),
    g.bodies.val[id.val]? = some b → Roles.closed b.kind = true →
    refs.scopes.levels.val[id.val]? = some l →
    id ∈ refs.scopes.order.val → Lifting.blocked s l.region = false →
    b.assignment = none → refs.facts.recovered.entries.val = [] →
    id ∈ s.system.order.val ∧ ∃ out xs recorded, Ownership.containsRows g b.output out ∧
      Roles.Uses g refs m id l out l.written.val xs ∧
      s.system.rows.val[id.val]? = some recorded ∧ recorded.val = xs.map Prod.fst ∧
      ∀ pair ∈ xs, ∃ u, s.system.uses.val[pair.1.val]? = some u ∧ u.role = pair.2 ∧
        (∀ e, g.nodes.val[pair.1.val]? = some e → Roles.bare e.term = true →
          u.callee = Roles.callee g refs pair.1)

/-- Construct the reading and the complete ordered plans on the selected
graph. The owner and target names used by each plan come from this same
selection, including blocked regions. -/
def SignatureConstruction : Prop :=
  (∃ t : RustM3.Units, ∃ out, t.val = RustM2.Encoding.units "Inc(x) = x + 1\nK = Inc + 0\n0" ∧
    katlang_kernel.run t = .ok out ∧ Required.Lift out.input) ∧
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
    ∃ d l a first original root staged,
      parser.parse t cap profile = .ok d ∧ acquire t d profile ops policy inputs = .ok l ∧
      katlang_kernel.begin l = .ok (first,original,root) ∧
      resolve first root = .ok staged ∧ with_modules t cap profile ops policy inputs = .ok a ∧
      a.selection = staged.selection ∧
      (staged.rewrites.complete = true →
        Lifting.Ready staged.selection staged.program staged.scopes ∧
        Lifting.Plans staged.selection staged.program staged.scopes
          staged.selection.system.equations.val staged.selection.answers.val staged.selection.plans.val ∧
        ∀ spell : Ownership.Spell, Function.Injective spell → ∃ m,
          Roles.Queries staged.selection staged.program
            ⟨staged.scopes,staged.facts,staged.map⟩ spell m ∧
          Survey staged.selection staged.program ⟨staged.scopes,staged.facts,staged.map⟩ m ∧
          WrittenSurvey staged.selection staged.program ⟨staged.scopes,staged.facts,staged.map⟩ m)

/-- The published access graph needs actual physical parents and one row
table on the same program. A stored row certificate must refer to this
root and each row must still have its original position. -/
def AccessConstruction : Prop :=
  (∃ t : RustM3.Units, ∃ out id spell wired,
    t.val = RustM2.Encoding.units "G(x) = { public P = x + 1\n0 }\nG.P" ∧
    katlang_kernel.run t = .ok out ∧ out.execution = none ∧
    out.input.root = some id ∧ Required.Charge out.input true ∧
    (∃ n, Required.DeniedAt out.input 1000 "P" n) ∧
    Rows.Decodes out.input.exposure out.input.program id spell wired ∧
    (∃ classified rounds,
      KatLang.deriveExposure (.algorithmExpr wired) = .complete classified rounds ∧
      KatLang.memberExposures classified = KatLang.memberExposures (.algorithmExpr wired) ∧
      (KatLang.neverPassingReads (.algorithmExpr wired)).map (·.map (·.member)) = some ["P"])) ∧
  (∃ t : RustM3.Units, ∃ out id spell wired r,
    t.val = RustM2.Encoding.units "1\nx\n0" ∧ katlang_kernel.run t = .ok out ∧
    out.input.admission = some .Admitted ∧ out.input.root = some id ∧
    Rows.Decodes out.input.exposure out.input.program id spell wired ∧
    out.input.exposure.rows = some r ∧ Rows.written r spell = [[],["x"],[]] ∧
    exposure.rows.Exposure.gate out.input.exposure out.input.program id = .ok (.Before 1#usize) ∧
    Rows.Observation out.input.exposure spell wired (.Before 1#usize)) ∧
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
    ∃ a, with_modules t cap profile ops policy inputs = .ok a ∧
      (∀ id, a.root = some id → RustM3.Projection.Eligible a →
        Access.Layout a.program a.scopes ∧ Access.Forest (Access.physical a.program a.scopes) ∧
        ∃ b, a.program.bodies.val[id.val]? = some b ∧
          ∀ r, a.exposure.rows = some r → Rows.Current r id b ∧
            ∃ xs ns, a.program.rows.val[b.output.val]? = some xs ∧
              xs.val.length = r.names.val.length ∧
              Rows.First (r.names.val.map (·.val)) r.first.val ns)

/-- Count the entire history even when storage is empty. A withheld
diagnostic prefix cannot erase the source history or a terminal limit. -/
def ReportHistory : Prop :=
  (∀ text keep errors links, Required.SupportCase text keep errors links →
    ∀ (cap : Usize) (profile : reader.Profile), 13 ≤ RustM3.Grammar.ceiling profile →
      ∃ t : RustM3.Units, ∃ a,
      t.val = RustM2.Encoding.units text ∧ analyze t cap profile = .ok a ∧
      Required.SupportDecision a keep errors links) ∧
  (∀ cap : Usize, ∃ t : RustM3.Units, ∃ a,
    t.val = RustM2.Encoding.units "open \"here\"\n2" ∧
    analyze t cap .Native = .ok a ∧ Loading.Skipped a.modules true ∧ a.admission = none ∧
    let atWord : source.Span := ⟨5#usize,11#usize⟩
    let syntaxError : diagnostics.Diagnostic := ⟨.Lexical .UnsupportedDouble,some atWord,.Error⟩
    let unavailable : reports.Notice := ⟨.Loading,some ⟨0#usize,atWord⟩,.Unavailable,.Error⟩
    RustM3.Retains a.document.diagnostics [syntaxError] (min cap.val 1000) ∧
    Reporting.Summary a.reports [syntaxError] [unavailable] (min cap.val 1000)) ∧
  (∀ (cap : Usize), ∀ row ∈ ["x","~x","x~","Tmp"],
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.beforeMiss row ++ "foo\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.ClosedTiming a cap.val row) ∧
  (∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ fault : Required.FixedError,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.fixedText row fault) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.Early a cap.val row fault) ∧
  (∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ dot supplied : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a pending b,
      t.val = RustM2.Encoding.units (Required.beforeOwner row dot ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (if supplied then "public k = 5" else "public Other = 5") ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      a.modules.deferred.val = [pending] ∧
      materialization.select_clause a pending.body table = .ok (some b) ∧
      Required.afterOwner a b cap.val row dot supplied pending.body) ∧
  (∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ dot supplied : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a,
      t.val = RustM2.Encoding.units (Required.stableText row dot) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (if supplied then "public k = 5" else "public Other = 5") ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.StableAbsent a cap.val row dot) ∧
  (∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ dot changeable supplied : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a,
      t.val = RustM2.Encoding.units (Required.ambiguityText row dot changeable) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (if supplied then "public k = 5" else "public Other = 5") ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.AmbiguityTiming a cap.val row dot changeable ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (changeable = true → ∃ b,
          materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterAmbiguity b cap.val row dot supplied pending.body)) ∧
  (∀ (cap : Usize) (kind : Required.MarkerScope) (prefixMark supplied : Bool),
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a,
      t.val = RustM2.Encoding.units (Required.graceText kind prefixMark) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (Required.graceModule kind supplied) ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.GraceTiming a cap.val kind ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (kind = .gain → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterGrace b cap.val supplied pending.body)) ∧
  (∀ (cap : Usize), ∀ key ∈ ["string","Algorithm","Invoke","Arguments"], ∀ two : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.intrinsicText key two) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.IntrinsicTiming a cap.val key two) ∧
  (∀ (cap : Usize), ∀ sample ∈ [("Q","Fam.Q","Q",false),
      ("Hidden","Fam.Hidden.Q","Hidden",false),("Hidden","1.Q","P",true)],
    ∃ t : RustM3.Units, ∃ a, t.val = RustM2.Encoding.units (Required.failedRead sample.1 sample.2.1) ∧
      analyze t cap .Native = .ok a ∧ Required.PathReport a cap.val sample.2.2.1 sample.2.2.2) ∧
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ∃ a,
    with_modules t cap profile ops policy inputs = .ok a ∧
    (Loading.RootRefusal t cap inputs a ∨
      ∃ early late, RustM3.Retains a.document.diagnostics early (min cap.val 1000) ∧
        Reporting.Summary a.reports early late (min cap.val 1000) ∧
        (∀ stop, a.meter.failure = some stop → stop ≠ .Cancelled →
          ∃ notice ∈ late, notice.reason = (match stop with
            | .Unconfirmed i => .Unconfirmed i
            | _ => .StaticLimit)) ∧
        (a.document.diagnostics.errors.val > 0 →
          Loading.Skipped a.modules true ∧ a.admission = none))

def SourceOutcomes (decision : graph.Graph → graph.Instance → admission.Verdict → Prop) : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ∃ a,
    with_modules t cap profile ops policy inputs = .ok a ∧
    (a.admission.isSome = true ↔ RustM3.Projection.Admissible a) ∧
    (∀ v, a.admission = some v →
      ∃ id, a.root = some id ∧ decision a.program id v) ∧
    (a.admission ≠ some .Admitted → deliver t a = .ok ⟨a,none⟩)

/-- The original decision covers all direct programs and every non-limit
verdict. A pending validation limit needs its own ordered meter trace. -/
def SourceVerdict : Prop :=
  SourceOutcomes (fun g id v => SourceDecision g id v ∨ PendingValidation g id v)

/-- A saved first-requiring row is on the program handed to the caller.
There is no decoding, ordering, successful runtime or table-validity premise. -/
def SavedRows : Prop :=
  ∀ t cap profile ops policy inputs a v r,
    with_modules t cap profile ops policy inputs = .ok a → a.admission = some v →
    a.exposure.rows = some r →
      ∃ (id : graph.Instance) (b : graph.Algorithm), a.root = some id ∧ a.document.root = some id ∧
        a.program.bodies.val[id.val]? = some b ∧ Rows.Current r id b ∧
        r.first.val < r.names.val.length ∧
        exposure.rows.Exposure.gate a.exposure a.program id = .ok (.Before r.first) ∧
        ∃ xs ns, a.program.rows.val[b.output.val]? = some xs ∧
          xs.val.length = r.names.val.length ∧
          Rows.First (r.names.val.map (·.val)) r.first.val ns ∧
          ∀ (spell : graph.Name → KatLang.Ident) (wired : KatLang.Algorithm),
            wired.output.length = xs.val.length →
            KatLang.rootRowGate? wired (Rows.written r spell) =
              some (wired.output.take r.first.val,ns.map spell)

/-- The bound must include at least a nonempty algorithm with a literal
output. Both kinds of entry are quantified, and no absence of declarations,
aliases, parents or sharing is assumed. The count includes the full graph,
unreachable storage included. Independently of this minimum, every
graph within the submitted context and path allowances must reach a
decision before a resource stop, including graphs with aliases. -/
def HostDecisionBound : Prop :=
  (∀ (count depth uses : Nat) (block : Bool), 0 < count →
    ((count ≤ 120 ∧ 0 < depth ∧ depth ≤ 290 ∧ uses = 1) ∨
     (count ≤ 7000 ∧ depth = 0 ∧ uses = count)) →
    ∃ qs e ids s g a,
      List.Forall₂ Host.Input.Dotted.matchesWrite (Host.Input.Dotted.requests count depth uses block) qs ∧
      Host.Input.Dotted.entry count depth block e ∧ Host.Input.Room qs ∧ Host.Input.FitsKeys qs ∧
      Host.Input.Calls qs ids s ∧ Host.Input.Record qs ids s ∧
      host.submit s e = .ok ⟨g,a,e,.Admitted⟩) ∧
  ∃ bound : Nat, 8 ≤ bound ∧
    ∀ (qs : List Host.Input.Request) (e : host.Entry), Host.Input.Room qs →
      Host.Input.FitsKeys qs →
      ∃ ids s g a v, Host.Input.Calls qs ids s ∧ Host.Input.Record qs ids s ∧
        Host.Registration.Packed s.arena s.access s.parents.val g a ∧
        host.submit s e = .ok ⟨g,a,e,v⟩ ∧
        (HostRules.FitsContexts g (Admit.start e) → ∀ stop, v ≠ .Limit stop) ∧
        (HostRules.nodeUnits g + HostRules.linkUnits g + g.levels.val.length +
          (g.bodies.val.map (fun (b : graph.Algorithm) =>
            Nat.add b.arms.val.length b.properties.val.length)).sum ≤ bound →
          ∀ stop, v ≠ .Limit stop)

end RustM4.Completion
