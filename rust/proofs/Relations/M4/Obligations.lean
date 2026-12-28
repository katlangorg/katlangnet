import Relations.M4.Caller
import Relations.M4.SubmissionLiteral
import Relations.M4.SubmissionSpace
import Relations.Occurrence
import Relations.M4.ResolvedPosition
import Relations.M4.RoundTrip
import Relations.M4.RoleInputs
import Relations.M4.FixedAccess
import Relations.M4.SlotPlan
import Relations.M4.Providers
import Relations.M4.Physical
import Relations.M4.Selected
import Relations.M4.LinkDomain
import Relations.M4.DependencyOrder
import Relations.M4.Pool
import Relations.M4.Votes
import Relations.M4.FirstRefusal
import Relations.M4.Identified
import Relations.M4.Registration
import Relations.M4.HostStorage
import Relations.M4.HostContexts
import Relations.M4.ShortWalk
import Relations.M4.ChargeLimits
import Relations.M4.HostImage
import Relations.M4.Builder
import Relations.M4.Priority
import Relations.M4.Wiring
import Relations.M4.Duplicates
import Relations.M4.Errors
import Relations.M4.CoreBridge
import Relations.M4.Reservation
import Relations.M4.Loading
import Relations.M4.Cardinality
import Relations.M4.Host
import Relations.M4.Intrinsic
import Relations.M4.ScanSpace
import Relations.M4.WrittenInventory
import Relations.M4.Written
import Relations.SyntaxLanguage
import Relations.Reports

/-! Claim roots over the actual entry points. These propositions mention
the measured operations. Their semantic predicates are defined separately
and audited for independence from the operations and from proof modules. -/

namespace RustM4

open Aeneas.Std katlang_kernel

def IntrinsicMiss : Prop :=
  ∀ (f : «structure».Facts) (n : graph.Name) (gap : «structure».Miss),
    ∃ r, «structure».queries.Facts.miss_route f n gap = .ok r ∧
      r = Lookup.fallback f.prelude n gap ∧
      exposure.collect.reads_fallback r = .ok (Lookup.ordinary f.prelude n)

def SourceGuards : Prop :=
  ∀ (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
      (ops : Slice prelude.Operation) (policy : budget.Policy) (inputs : Option modules.source.Inputs),
    ∃ d history, parser.parse t cap profile = .ok d ∧
      RustM3.Spec RustM3.Grammar.language t cap profile d ∧
      RustM3.Retains d.diagnostics history (min cap.val 1000) ∧
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
        (Loading.RootRefusal t cap inputs a ∧ deliver t a = .ok ⟨a,none⟩) ∨
        (¬ Loading.Over t inputs ∧ a.document = d ∧
        (inputs = none → Loading.Skipped a.modules (history.any RustM3.errorBit)) ∧
        (history.any RustM3.errorBit = true →
          Loading.Skipped a.modules true ∧ a.modules.published = false ∧
          a.admission = none ∧ deliver t a = .ok ⟨a,none⟩))

def AdmissionErrors : Prop :=
  ∀ (g : graph.Graph) (v : admission.Violation), Admit.Translatable g v →
    ∃ e, admission.translate g v = .ok e ∧ Admit.Recorded g v e ∧
      ∀ n, Admit.rejected n g e =
        (Admit.means n g v).map KatLang.AdmissionViolation.toError

def RegisteredLevels : Prop :=
  ∀ s : host.Submission, Host.Registered s → Host.Registration.Fits s.arena s.access s.parents.val →
    ∃ t w, host.submit_loop ⟨alloc.vec.Vec.deref s.parents,0⟩ s.arena s.access = .ok (t,w) ∧
      Host.Registration.Packed s.arena s.access s.parents.val t w ∧ Host.Maps s t

def ParentOrder : Prop :=
  ∀ (g : graph.Graph) (d : ParentGraph.Network) (p : preflight.Part),
    ParentGraph.Describes g d → p ∈ d.nodes →
    ∃ r b, admission.order.parents g p = .ok r ∧ ParentGraph.Order d p r.val ∧
      admission.provenance.incoming g (alloc.vec.Vec.deref r) = .ok b ∧
      (b = true ↔ ParentGraph.Misplaced g d p)

/-- After the comparison of declarations and names the rules of the last
stage decide: the first fault in written order, or admission. -/
def ValidatedSubmission (s : host.Submission) (e : host.Entry)
    (g : graph.Graph) (a : alloc.vec.Vec host.Access) (b : ParentGraph.Network)
    (xs : List preflight.Part) : Prop :=
  (xs.findSome? (Admit.Walk.sameLevel g) = none →
    g.names.words.val.length < Usize.max →
      ∃ v, HostRules.Limits g v ∧ (HostRules.Stopped g e v ∨
        (HostRules.Validated g b e v ∧ ∀ w, HostRules.Validated g b e w → w = v)) ∧
        (HostRules.DataRoot g (Admit.start e) → HostRules.PlainResult g (Admit.start e) v) ∧
        host.submit s e = .ok ⟨g,a,e,v⟩) ∧
  (∀ m, xs.findSome? (Admit.Walk.sameLevel g) = some m →
    ∃ p, g.members.val[m.val]? = some p ∧
      host.submit s e = .ok ⟨g,a,e,.Refused ⟨.Duplicate m,p.site⟩⟩)

def ComparedSubmission (s : host.Submission) (e : host.Entry)
    (g : graph.Graph) (a : alloc.vec.Vec host.Access)
    (b : ParentGraph.Network) : Prop :=
  ∃ c, Written.Keys.FirstConflict g (alloc.vec.Vec.deref a) b (Admit.start e) c ∧
    (match c with
    | some diff => ∃ atSite, Admit.blame g diff = some atSite ∧
        host.submit s e = .ok ⟨g,a,e,.Refused ⟨.Declaration diff,atSite⟩⟩
    | none => ∀ xs, ParentGraph.Tour b [] [Admit.start e] xs → ValidatedSubmission s e g a b xs)

def DistinctSubmission (s : host.Submission) (e : host.Entry)
    (g : graph.Graph) (a : alloc.vec.Vec host.Access)
    (b : ParentGraph.Network) : Prop :=
  ∀ xs, ParentGraph.Tour b [] [Admit.start e] xs → (Admit.Walk.stamps g xs).Nodup →
    ValidatedSubmission s e g a b xs

def HostRoute (s : host.Submission) (e : host.Entry) : Prop :=
  ∃ g a, Host.Registration.Packed s.arena s.access s.parents.val g a ∧ Host.Maps s g ∧
    ((¬Host.WellFormed s e g a ∧ host.submit s e = .ok ⟨g,a,e,.Malformed⟩) ∨
     (Host.WellFormed s e g a ∧ ∃ (d : Structural.Diagram) (r : ParentGraph.Network),
      Structural.Layout g .Evaluation d ∧ ParentGraph.Describes g r ∧
      Admit.start e ∈ d.nodes ∧ r.nodes = d.nodes ∧ r.children = d.edges ∧
      ((¬Structural.Below d (Admit.start e) 300 ∧ ∃ err, host.submit s e = .ok ⟨g,a,e,.Structure err⟩ ∧
            Structural.FirstRefusal g .Evaluation d 300#usize (Admit.start e) err) ∨
       (Structural.Below d (Admit.start e) 300 ∧ ∃ ps : alloc.vec.Vec graph.Parent,
        ParentGraph.Order r (Admit.start e) ps.val ∧
        (Host.WordSpace s → s.arena.rows.val[0]?.map (·.val) = some [] →
          admission.provenance.verify g (alloc.vec.Vec.deref ps) = .ok none) ∧
        (Host.ScanSpace s → ∃ b st, Admit.Walk.Table g b ∧ Admit.start e ∈ b.nodes ∧ b.nodes.Nodup ∧
          (∀ p, p ∈ b.nodes ↔ ParentGraph.Reached r (Admit.start e) p) ∧
          admission.order.declarations g (Admit.start e) = .ok st ∧
          Admit.Walk.Sequence g b (Admit.start e) st ∧
          (Host.WordSpace s → s.arena.rows.val[0]?.map (·.val) = some [] →
            DistinctSubmission s e g a b ∧
            (Written.Keys.Room g (alloc.vec.Vec.deref a) → ComparedSubmission s e g a b))) ∧
        host.submit s e = Aeneas.Std.bind
          (admission.identified g (alloc.vec.Vec.deref a) e (alloc.vec.Vec.deref ps))
          (fun v => .ok ⟨g,a,e,v⟩)))))

def HostPreflight : Prop :=
  ∀ s : host.Submission, Host.Registered s → Host.Registration.Fits s.arena s.access s.parents.val →
    Host.Storage.Stored s.arena → Host.Storage.Space s.arena s.parents.val →
    ∀ e, HostRoute s e

/-- Inside the depth limit a representable entry has one canonical
image. Verdict existence needs room for names and either distinct
declarations or space for their tapes. A resource stop is separate
from admission. For a declaration refusal with repeated identities,
canonical comparison also requires Plain and Printed. The independent
written verdict retains every stored number bit on the same packed graph.
It needs room for the tapes and no canonical comparison premise. -/
structure HostAnswer (s : host.Submission) (e : host.Entry) (g : graph.Graph)
    (a : alloc.vec.Vec host.Access) : Prop where
  written : Written.Keys.Room g (alloc.vec.Vec.deref a) →
    ∃ b st, Admit.Walk.Table g b ∧ Admit.start e ∈ b.nodes ∧
      Admit.Walk.Sequence g b (Admit.start e) st ∧ ComparedSubmission s e g a b
  image : HostTree.Representable g e → ∃ l stage, HostTree.Image g a.val l e stage
  one : ∀ l l' x y, HostTree.Image g a.val l e x → HostTree.Image g a.val l' e y → x = y
  verdict : s.arena.names.words.val.length < Usize.max →
    (HostTree.Distinct g e ∨ Written.Keys.Room g (alloc.vec.Vec.deref a)) →
    ∃ v, host.submit s e = .ok ⟨g,a,e,v⟩ ∧ HostRules.AfterStructure g v ∧
      (HostRules.DataRoot g (Admit.start e) → HostRules.PlainResult g (Admit.start e) v) ∧
      ∀ l stage, HostTree.Image g a.val l e stage →
      (∀ f c, v = .Refused f → f.violation = .Declaration c →
        HostTree.Distinct g e ∨ (HostTree.Plain g ∧ HostTree.Printed)) →
      HostRules.Stopped g e v ∨ HostTree.Judged l g v stage

def HostResult (s : host.Submission) (e : host.Entry) : Prop :=
    ∃ g a, Host.Registration.Packed s.arena s.access s.parents.val g a ∧
      ((¬Host.WellFormed s e g a ∧ host.submit s e = .ok ⟨g,a,e,.Malformed⟩) ∨
       (Host.WellFormed s e g a ∧ ∃ d : Structural.Diagram,
        Structural.Layout g .Evaluation d ∧ Admit.start e ∈ d.nodes ∧
        ((¬Structural.Below d (Admit.start e) 300 ∧
            ∃ err, host.submit s e = .ok ⟨g,a,e,.Structure err⟩ ∧
            Structural.FirstRefusal g .Evaluation d 300#usize (Admit.start e) err) ∨
         (Structural.Below d (Admit.start e) 300 ∧ HostAnswer s e g a))))

/-- A handle out of range, a family with members of its own and a tree
deeper than the evaluator admits end before the canonical rules. -/
def HostVerdict : Prop :=
  ∀ (s : host.Submission) (levels : List host.Level) (e : host.Entry),
    Host.Built s levels → Host.Compact s → HostResult s e

/-- Start with the caller's requests. No successful operation, graph
contents, allocation bounds on intermediate states or final answer are
assumed. Handles in the request arguments need not be valid. -/
def SubmissionVerdict : Prop :=
  ∀ (qs : List Host.Input.Request) (e : host.Entry), Host.Input.Room qs →
    ∃ ids s, Host.Input.Calls qs ids s ∧ Host.Input.Record qs ids s ∧
      s.arena.names.words.val.length < Usize.max ∧
      (Host.Input.FitsKeys qs → ∀ g a, Host.Registration.Packed s.arena s.access s.parents.val g a →
        Written.Keys.Room g (alloc.vec.Vec.deref a)) ∧ HostResult s e

def HostBounds : Prop :=
  ∀ (g : graph.Graph) (a : Slice host.Access) (count : Usize) (entry : host.Entry),
    ∃ b, host.bounds.valid g a count entry = .ok b ∧
      (b = true ↔ Host.Bounds.Valid g a count.val entry)

def IncomingTokens : Prop :=
  ∀ (g : graph.Graph) (parents : Slice graph.Parent),
    (∀ p ∈ parents.val, p.val < g.levels.val.length) →
    ∃ b, admission.provenance.incoming g parents = .ok b ∧
      (b = true ↔ ∃ p ∈ parents.val, Host.Misplaced g p)

def ZeroSupply : Prop :=
  ∀ (g : graph.Graph) (id : graph.Patterns) (xs : alloc.vec.Vec graph.Pattern),
    g.patterns.val[id.val]? = some xs →
    signature.shapes.requires g id = .ok (Cardinality.required xs.val)

def HostLiteral : Prop :=
  ∀ (text : Slice U16) (negative : Bool),
    ∃ out, host.literal text negative = .ok out ∧ Host.Input.Literal text negative out

def LiteralRecords : Prop :=
  ∀ (doc : raw.Document) (i : lexer.NumberId) (s : Bool) (m : decimal.Magnitude),
    doc.numbers.val[i.val]? = some m → Representable m.coefficient.val m.quantum.val →
    ∃ n, lower.number doc i s = .ok n ∧ FiniteRecord s m.coefficient.val m.quantum.val n

def AdmittedExecution : Prop :=
  ∀ t out r, katlang_kernel.run t = .ok out → out.execution = some (.Ok r) →
    out.input.admission = some .Admitted ∧
      ∃ id program, out.input.root = some id ∧
        exposure.rows.Exposure.gate out.input.exposure out.input.program id = .ok .Ready ∧
        elaboration.elaborate t out.input id = .ok (.Ok program) ∧
        evaluation.execute program = .ok (.Ok r) ∧
        Items.Agrees out.input.program id program ∧ RustM2.Projected t (.Ok r)

def UniqueClauseView : Prop :=
  ∀ (g : graph.Graph) k x y, CoreView.View g k x → CoreView.View g k y → x = y

open RustM3 in
def SourcedGroups : Prop :=
  ∀ (t : RustM3.Units) (cap : Usize) (profile : reader.Profile),
    ∃ d g, parser.parse t cap profile = .ok d ∧ Spec Grammar.language t cap profile d ∧
      graph.Graph.empty = .ok g ∧
      (Lowering.Budget 0#usize g t d →
        ∃ h, lower.append 0#usize t d g = .ok (Lowering.baseOf 0#usize g,h) ∧
          lower.root (Lowering.baseOf 0#usize g) d = .ok d.root ∧
          (∀ {root tag a rest}, Storage.Corresponds d (some root) →
            Clauses.Within root (.declaration (.clauses tag a rest)) →
            CoreView.Domain t d (.branches (a::rest)) →
            CoreView.SeparateUses (Lowering.baseOf 0#usize g) d.tree d.root →
              ∃ bs, CoreView.Projects (Lowering.baseOf 0#usize g) t d h tag (a::rest) bs ∧
                Clauses.Produces tag.kind bs (KatLang.Algorithm.elaborateClauseGroup bs)) ∧
          ∀ ops policy inputs a, with_modules t cap profile ops policy inputs = .ok a →
            Loading.RootRefusal t cap inputs a ∨
            (¬ Loading.Over t inputs ∧ ∃ p v l, prelude.install h ops = .ok (p,v) ∧
              acquire t d profile ops policy inputs = .ok l ∧
              l.document = d ∧ l.root = d.root ∧ l.region = Lowering.baseOf 0#usize g ∧
              l.prelude = p ∧ katlang_kernel.complete l = .ok a))

def StoredRepresentations : Prop :=
  ∀ (g : graph.Graph) (a : Slice host.Access) (i j : graph.Node) (x y : graph.Number),
    i ≠ j → Written.NodeNumber g i x → Written.NodeNumber g j y →
    ∃ s t u p q, admission.written.Shapes.new = .ok s ∧
      admission.written.Shapes.visit s g a (.Expr i) = .ok t ∧
      admission.written.Shapes.visit t g a (.Expr j) = .ok u ∧
      admission.written.Shapes.node u i = .ok p ∧ admission.written.Shapes.node u j = .ok q ∧
      (p = q ↔ SameWrittenNumber x y)

def SelectionRule : Prop :=
  ∀ d rule sys fuel, Votes.Covered d rule (Votes.table sys fuel) →
    ∃ reason, signature.search.Rule.failure rule = .ok reason ∧
      Votes.result d rule.chosen reason (KatLang.SignatureCompletion.select sys fuel)

def LiftingPlans : Prop :=
  ∀ (s : signature.Selection) (g : graph.Graph) (env : scope.Scopes) (m : budget.Meter),
    Lifting.Ready s g env → m.failure = none →
    m.storage.val + ((Lifting.pending s).map (Lifting.capacity g s)).sum ≤ m.max_storage.val →
    ∃ t b, signature.seal.Selection.seal s g env m = .ok (t,b) ∧ b.failure = none ∧
      Lifting.Prepared s t g env ∧
      b.storage.val = m.storage.val + ((Lifting.pending s).map (Lifting.capacity g s)).sum

def PhysicalOwners : Prop :=
  ∀ (g : graph.Graph) (s : scope.Scopes) (height : graph.Instance → Nat),
    Access.Layout g s → Access.Ranked (Access.physical g s) height →
      ∃ l xs, exposure.levels.Levels.new g s = .ok l ∧
        l.links.val = Access.physical g s ∧ Access.Tree l xs ∧
        ∀ (i : graph.Instance), i.val < g.bodies.val.length → ∀ owner,
          ∃ k, exposure.levels.Levels.depth l i owner = .ok k ∧
            k.map UScalar.val = Access.distance owner (xs i)

def OuterLookup : Prop :=
  ∀ (g : graph.Graph) (p : prelude.Prelude) (base math : graph.Algorithm)
    (spell : Ownership.Spell) (mode : scope.Chain) (i : graph.Instance) (n : graph.Name),
    Ownership.Outer g p base math → Function.Injective spell → i.val < g.bodies.val.length →
    ∃ s levels rs, scope.build g p none = .ok s ∧ Ownership.namespaces g p base math s.properties ∧
      Ownership.Parents s spell mode (some i) levels ∧
      Ownership.Chain s n (spell n) mode (some i) rs ∧ rs.map Ownership.Row.core = levels ∧
      ∀ answer, scope.Scopes.select s i n mode = .ok answer ↔
        Ownership.project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer

def EagerLookup : Prop :=
  ∀ (g : graph.Graph) (p : prelude.Prelude) (root : graph.Instance) (a base math : graph.Algorithm)
    (spell : Ownership.Spell),
    Ownership.Outer g p base math → g.bodies.val[root.val]? = some a →
    Ownership.SafeGraph g p root a base math → (∀ b ∈ g.bodies.val, b.pending = false) →
    Function.Injective spell →
    ∃ start t, scope.build g p (some root) = .ok t ∧
      Ownership.Initial start g p base math ∧ Ownership.namespaces g p base math start.properties ∧
      Ownership.Prefix g p start (Ownership.firstTask p root a) t [] ∧ Ownership.Directory g t ∧
      ∀ (mode : scope.Chain) (i : graph.Instance), i.val < g.bodies.val.length →
      ∀ n, ∃ levels rs, Ownership.Parents t spell mode (some i) levels ∧
        Ownership.Chain t n (spell n) mode (some i) rs ∧ rs.map Ownership.Row.core = levels ∧
        ∀ answer, scope.Scopes.select t i n mode = .ok answer ↔
          Ownership.project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer

def SignatureReads : Prop :=
  ∀ (raw : graph.Graph) (p : prelude.Prelude) (root : graph.Instance) (a base math : graph.Algorithm),
    Ownership.Outer raw p base math → raw.bodies.val[root.val]? = some a →
    Ownership.SafeGraph raw p root a base math → (∀ item ∈ raw.bodies.val, item.pending = false) →
    ∃ env, scope.build raw p (some root) = .ok env ∧
      ∀ (g : graph.Graph) (f : «structure».Facts) (map : overlay.Map) (s : signature.Selection)
        (spell : Ownership.Spell) (m : Roles.Inputs) i k e xs clock,
        Function.Injective spell → Roles.Queries s g ⟨env,f,map⟩ spell m →
        Roles.Reading g ⟨env,f,map⟩ m s.system i k e xs → Roles.Funded m s.gates clock →
        ∃ z after, signature.equations.Selection.references s g env f map i clock = .ok (z,after) ∧
          Roles.Filled g ⟨env,f,map⟩ m s.system i k e xs z.system ∧ Roles.Funded m z.gates after

/-- The facts may be at any stage of the solver. Their table of public
declarations is the one that the initial facts carry. -/
def ProviderOrder : Prop :=
  ∀ (g : graph.Graph) (p : prelude.Prelude) (root : graph.Instance) (a base math : graph.Algorithm)
    (f : «structure».Facts) (c : «structure».solve.Changes) (i : graph.Instance)
    (b : graph.Algorithm) (v : «structure».Summary) ns sizes,
    Ownership.Outer g p base math → g.bodies.val[root.val]? = some a →
    Ownership.SafeGraph g p root a base math → (∀ item ∈ g.bodies.val, item.pending = false) →
    Lookup.Addressed g f → f.summaries.val[i.val]? = some v → v.closed = false →
    g.bodies.val[i.val]? = some b → Ownership.containsRows g b.opens ns →
    List.Forall₂ (Lookup.Depth g) ns sizes → c.dependencies.val.length + sizes.sum ≤ Usize.max →
    Ownership.IndexLayout f.offers.provided → f.offers.provided.entries.val.length + ns.length ≤ Usize.max →
    ∃ s, scope.build g p (some root) = .ok s ∧
      ∀ empty first, «structure».Facts.empty p = .ok empty →
        «structure».Facts.extend empty g s = .ok first → f.offered = first.offered →
        ∃ t d, «structure».opens.Facts.providers f g s i c = .ok (t,d) ∧
          Lookup.Providers g s f i ns t

/-- The order-independent selector needs a per-reading classifier contract,
including the interpretation of a partial assignment. It needs no assumption
about which readings are visited or how many trials can finish. -/
def GroundedSelection : Prop :=
  ∀ (d : Support.Domain) (g : graph.Graph) (s : Support.Reading) (env : scope.Scopes)
    (sys : signature.System) (h : Support.Table) (o : Support.Outlook) (read : Votes.Decoding)
    (m : budget.Meter), d.links.val.length + 2 ≤ Usize.max → o.ready g s →
    (d.links.val.Nodup ∧ Support.agrees h o d read ∧
      (∀ g s, o.ready g s → Support.space s d.links.val) ∧
      ∀ g s u (a : Support.Assignment) (b : budget.Meter), o.ready g s →
        a.values.val.length = d.links.val.length → Support.Marked s u d.links.val a.values.val →
        b.failure = none →
        ∃ t p clock, signature.rounds.Reading.classify u g env sys d b = .ok (t,p,clock) ∧
          (clock.failure = none → o.ready p t ∧
            (∀ k ∈ d.links.val, k.val < t.cells.val.length) ∧
            Support.Independent d.links.val o.meaning a t ∧
            (Support.Complete a.values.val → o.computed a t))) →
    ∃ v g' s' clock, signature.search.Domain.solve d g env sys s m = .ok (v,g',s',clock) ∧
      (clock.failure = none → o.ready g' s' ∧
        Votes.result read v.chosen v.failure (KatLang.SignatureCompletion.select h.model h.fuel))

def LinkDomain : Prop :=
  ∀ (sys : signature.System) (xs : Slice signature.Key), Support.localKeys sys xs.val →
    xs.val.Nodup → (Support.watching sys xs.val).length ≤ Usize.max →
    ∃ d, signature.components.Domain.of sys xs = .ok d ∧ Support.Formed sys xs.val d

def CompleteGuards : Prop :=
  ∀ (g : graph.Graph) (sys : signature.System) (s base : Support.Reading) (d : Support.Domain)
    (h : Support.Table) (decode : Support.Decode) (a : Support.Assignment)
    (home : Support.Home) (i : Usize) (prior keys : List signature.Key),
    Support.Earlier sys d base home i.val prior keys →
    List.Forall₂ (Support.Value base) d.links.val a.values.val → Support.Complete a.values.val →
    Support.Sweep h d decode a base s prior → keys.any (Support.delayed g s sys home i) = false

def StructuralBudget : Prop :=
  ∀ (g : graph.Graph) (q : preflight.Profile) (d : Structural.Diagram)
    (p : preflight.Part) (limit : Usize), Structural.Layout g q d → p ∈ d.nodes →
    limit.val < Usize.max →
    (∃ h, preflight.check g p limit q = .ok (.Ok h) ∧
      Structural.ExactHeight d p h.val ∧ h.val ≤ limit.val) ∨
    (∃ err, preflight.check g p limit q = .ok (.Err err) ∧ ¬Structural.Below d p limit.val ∧
      Structural.FirstRefusal g q d limit p err)

def StructuralChildren : Prop :=
  ∀ (g : graph.Graph) (p : preflight.Part) (xs : List Structural.Arc) (last : Bool),
    Structural.Children g last p xs → ∀ i : Usize,
      preflight.edges.child g p i last = .ok (xs[i.val]?)

def RowOwnership : Prop :=
  ∀ (g : graph.Graph) (l : scope.Level) (id : graph.Instance) (a : graph.Algorithm) nodes counts,
    g.bodies.val[id.val]? = some a → Ownership.containsRows g a.output nodes →
    List.Forall₂ (Ownership.HolderCost g) a.properties.val counts →
    l.written.val.length + nodes.length + counts.sum ≤ Usize.max →
    ∃ v rows, scope.Level.rows l g id = .ok {l with written := v} ∧
      v.val = l.written.val ++ rows ∧ Ownership.Written g id rows

def ExposureSetup : Prop :=
  ∀ (g : graph.Graph) (s : scope.Scopes) (height : graph.Instance → Nat) (m : budget.Meter),
    Access.Layout g s → Access.Ranked (Access.physical g s) height →
    4 * g.bodies.val.length ≤ Usize.max →
    ∃ f xs, exposure.Flow.new g s m = .ok f ∧ f.clock = m ∧
      f.levels.links.val = Access.physical g s ∧ f.levels.links.val.length = g.bodies.val.length ∧
      Access.Tree f.levels xs ∧ Access.Planned g.bodies.val.length f ∧
      f.row_slots.val = [] ∧ f.distinct.entries.val = [] ∧ f.accepted.entries.val = [] ∧
      f.bundles.entries.val = [] ∧ f.joined.entries.val = []

def AccessReports : Prop :=
  ∀ (g : graph.Graph) (ds : alloc.vec.Vec Access.Denial) prior early late cap,
    (∀ d ∈ ds.val, Access.Addressed g d) →
    Reporting.Summary prior early late cap →
    early.length + late.length + ds.val.length ≤ Usize.max →
    ∃ out, reports.Reports.denials prior g (alloc.vec.Vec.deref ds) = .ok out ∧
      Reporting.Summary out early (late ++ ds.val.filterMap (Access.issue g)) cap

def ExposureRounds : Prop :=
  ∀ (program : KatLang.Expr) (extra : List KatLang.PropDef)
    (m : Access.Judgment.Model) (shape : KatLang.Expr → Prop),
    Access.Judgment.Basis m (KatLang.exposurePrelude extra) shape (KatLang.eraseExposure program) →
      ∃ c r, KatLang.deriveExposure program extra = .complete c r ∧
        Access.Judgment.Faithful m c ∧ shape c ∧ KatLang.exposureRuleClosed c extra = true ∧
        KatLang.neverPassingReads program extra =
          some (KatLang.NavigationSourceDomain.neverPassingReadsIn (KatLang.exposurePrelude extra) c)

end RustM4
