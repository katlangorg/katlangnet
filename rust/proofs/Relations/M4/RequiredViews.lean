import Relations.Encoding
import Relations.M4.Spelling
import Relations.M4.Selected
import Relations.M4.RoleInputs
import Relations.M4.Reports

/-! Source observations that make the completion claims non-vacuous.
The spelling, position in the submitted declaration and produced body
are read together. A graph containing an unrelated matching node cannot
witness a required call. -/

namespace RustM4.Required

open Aeneas.Std katlang_kernel

def word (g : graph.Graph) (n : graph.Name) (text : String) : Prop :=
  Words.Spells g.names n (.text (RustM2.Encoding.units text))

def member (g : graph.Graph) (owner : graph.Instance) (text : String)
    (key : graph.Member) (body : graph.Instance) : Prop :=
  ∃ b p, g.bodies.val[owner.val]? = some b ∧ key ∈ b.properties.val ∧
    g.members.val[key.val]? = some p ∧ p.owner = owner ∧ p.body = body ∧ word g p.name text

def term (g : graph.Graph) (n : graph.Node) (t : graph.Term) : Prop :=
  ∃ e, g.nodes.val[n.val]? = some e ∧ e.term = t

def single (g : graph.Graph) (i : graph.Rows) (n : graph.Node) : Prop :=
  ∃ xs, g.rows.val[i.val]? = some xs ∧ xs.val = [n]

def parameter (g : graph.Graph) (i : graph.Instance) (x : graph.Name) : Prop :=
  ∃ b xs p c, g.bodies.val[i.val]? = some b ∧ g.patterns.val[b.parameters.val]? = some xs ∧
    xs.val = [p] ∧ p.kind = .Bind c ∧ c.name = x ∧ c.mode = .Normal

/-- K reads exactly one external callable in value position. That read
contributes to the selected head and is the callee of the inserted call. -/
def Lift (a : Analysis) : Prop :=
  let g := a.program
  let s := a.selection
  a.admission = some .Admitted ∧
  ∃ root inc k target owner x, ∃ key : signature.Key, ∃ eq ref p,
    ∃ u : signature.Use, ∃ b out call rhs args argument spelling,
    a.root = some root ∧ member g root "Inc" inc target ∧ member g root "K" k owner ∧
    word g x "x" ∧ parameter g target x ∧ parameter g owner x ∧
    s.system.signatures.val[owner.val]? = some (.Known (.Equation key)) ∧
    s.system.equations.val[key.val]? = some eq ∧ eq.owner = owner ∧
    eq.reads.val = [⟨ref,target,.External p,none⟩] ∧
    s.system.uses.val[ref.val]? = some u ∧ u.role = .Value ∧
    u.callee = some target ∧ u.demand = some ⟨ref,target,p⟩ ∧
    g.bodies.val[owner.val]? = some b ∧
    (Lifting.answer s key).map (·.patterns) = some b.parameters ∧
    single g b.output out ∧ term g out (.Binary .Plus call rhs) ∧
    term g call (.Call ref args) ∧ term g ref (.Read spelling) ∧ word g spelling "Inc" ∧
    single g args argument ∧ term g argument (.Parameter x)

def Provider (a : Analysis) : Prop :=
  let g := a.program
  a.admission = some .Admitted ∧
  ∃ root lib provider x literal declared owner y b out left right n ref,
    a.root = some root ∧ member g root "Lib" lib provider ∧
    member g provider "X" x literal ∧ member g root "A" declared owner ∧
    word g y "y" ∧ parameter g owner y ∧ g.bodies.val[owner.val]? = some b ∧
    single g b.output out ∧ term g out (.Binary .Plus left right) ∧
    term g left (.Read n) ∧ word g n "X" ∧ term g right (.Parameter y) ∧
    a.facts.references.val[left.val]? = some ref ∧ ref.resolution = .Opened root x

/-- Identify the retained occurrence and the reason, including in the
case where no individual notice fits. Earlier syntax is empty here. -/
def DeniedAt (a : Analysis) (cap : Nat) (key : String) (n : graph.Node) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.admission = none ∧
  ∃ d : exposure.checks.Denied, ∃ e, d.read = n ∧ word a.program d.name key ∧
    a.program.nodes.val[d.read.val]? = some e ∧
    Reporting.Summary a.reports [] [⟨.Exposure,e.site,.Denied d,.Error⟩] (min cap 1000)

def Charge (a : Analysis) (charged : Bool) : Prop :=
  let g := a.program
  ∃ root gKey owner p body req, a.root = some root ∧ member g root "G" gKey owner ∧
    member g owner "P" p body ∧ a.exposure.members.val[p.val]? = some req ∧
    if charged then ∃ r, req.val = [r] ∧ r.owner = owner ∧ r.depth = 0#usize ∧ word g r.name "x"
    else req.val = []

/-- The fallback is a real node with the written member's spelling and
location, including when a failed path makes dispatch impossible. -/
def StoredDot (a : Analysis) (dot receiver : graph.Node) (key : String)
    (route : «structure».Route) : Prop :=
  ∃ spelling site fall e place,
    term a.program dot (.Dot receiver spelling (some site) none fall) ∧
    word a.program spelling key ∧
    a.program.nodes.val[fall.val]? = some e ∧ e.term = .Read spelling ∧ e.site = some site ∧
    a.map.places.val[dot.val]? = some place ∧ place.route = route

/-- The reported read belongs to this path. On a branch-only edge
the report points at that edge. An actual extension instead makes the
outer member require its owner's parameter and blocks the final read. -/
def PathReport (a : Analysis) (cap : Nat) (key : String) (charged : Bool) : Prop :=
  Charge a charged ∧
  ∃ root gKey owner p body b out dot rhs receiver,
    a.root = some root ∧ member a.program root "G" gKey owner ∧
    member a.program owner "P" p body ∧ a.program.bodies.val[body.val]? = some b ∧
    single a.program b.output out ∧ term a.program out (.Binary .Plus dot rhs) ∧
    if charged then
      ∃ miss head final, StoredDot a dot receiver "Q" (.Extension miss) ∧
        a.program.bodies.val[root.val]? = some head ∧ single a.program head.output final ∧
        DeniedAt a cap key final
    else if key = "Q" then
      ∃ family, StoredDot a dot receiver key (.BranchOnly family) ∧ DeniedAt a cap key dot
    else
      ∃ base family, StoredDot a dot receiver "Q" .Failure ∧
        StoredDot a receiver base key (.BranchOnly family) ∧ DeniedAt a cap key receiver

def failedRead (decl path : String) : String :=
  "G(x) = {\n    Fam(1) = {\n        " ++ decl ++ " = 1\n        0\n    }\n    Q = x + 1\n" ++
    "    public P = " ++ path ++ " + 0\n    0\n}\nG.P"

/-- MOD-10. The member location below is measured in UTF-16 units.
Moving a marker on the previous line can change the absolute offset. -/
def beforeMiss (row : String) : String :=
  "H(0) = 42\nH(n) = {\nTmp = load('https://katlang.org/fixed-verdicts/a.kat')\nA = " ++
    row ++ "\nG() = A."

/-- For x with either marker or neither, the initial error belongs to
the fallback in G. The control aliases the pending module itself. Its
structure is unknown until selection. No case needs an initial fetch. -/
def ClosedTiming (a : Analysis) (cap : Nat) (row : String) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧ a.provisional = false ∧
  ∃ pending, a.modules.deferred.val = [pending] ∧
    if row = "Tmp" then
      a.admission = some .Admitted ∧ a.modules.published = true ∧
      Reporting.Summary a.reports [] [] (min cap 1000)
    else
      a.admission = none ∧ a.modules.published = false ∧
      ∃ slot owner body out place dot receiver field loc, ∃ fall : graph.Node, ∃ route binding,
        member a.program pending.body "G" slot owner ∧
        a.program.bodies.val[owner.val]? = some body ∧ single a.program body.output out ∧
        a.map.places.val[out.val]? = some place ∧ place.origin = .Written dot ∧
        place.route = .Extension .Always ∧
        a.facts.references.val[dot.val]? = some route ∧ route.route = .Extension .Always ∧
        a.facts.references.val[fall.val]? = some binding ∧ binding.resolution = .Missing ∧
        term a.program dot (.Dot receiver field (some loc) none fall) ∧
        term a.program fall (.Read field) ∧ word a.program field "foo" ∧
        loc.unit = 0#usize ∧ loc.span.start.val = (RustM2.Encoding.units (beforeMiss row)).length ∧
        loc.span.end.val = loc.span.start.val + 3 ∧
        Reporting.Summary a.reports []
          [⟨.Detection,some loc,.Detection (.Undeclared owner field (some dot)),.Error⟩] (min cap 1000)

/-- A direct holder points at the exact source whose public member
carries that unit's coordinates in the final, post-rewrite graph. -/
def Installed (g : graph.Graph) (key : graph.Member) (owner id : graph.Instance)
    (unit : graph.Unit) (s : modules.source.Source) (holder url exportName : String) : Prop :=
  member g owner holder key id ∧ word g s.url url ∧ s.completed = true ∧ s.root = some id ∧
  ∃ b k p site, g.bodies.val[id.val]? = some b ∧ b.module = some unit ∧
    b.properties.val = [k] ∧ g.members.val[k.val]? = some p ∧ p.owner = id ∧
    p.public = true ∧ word g p.name exportName ∧ p.site = some site ∧ site.unit = unit

def Provided (r : modules.source.Resource) (url sourceText : String) : Prop :=
  r.canonical.val = RustM2.Encoding.units url ∧ r.aliases.val = [] ∧
    ∃ t, r.response = .Source t ∧ t.val = RustM2.Encoding.units sourceText

def TwoImports (a : Analysis) : Prop :=
  a.admission = some .Admitted ∧ a.modules.published = true ∧ a.reports.count.val = 0 ∧
  ∃ root w x y u v i j first second,
    a.root = some root ∧ a.program.bodies.val[root.val]? = some w ∧
    w.properties.val = [x,y] ∧ a.modules.sources.val = [u,v] ∧
    a.modules.requests.val = [u.url,v.url] ∧ a.modules.splices.val = [first,second] ∧
    first.unit = 1#usize ∧ second.unit = 2#usize ∧ first.written ≠ second.written ∧
    first.owner = 0#usize ∧ second.owner = 0#usize ∧
    first.cached = false ∧ second.cached = false ∧ i ≠ j ∧
    Installed a.program x root i first.unit u "A" "a" "X" ∧
    Installed a.program y root j second.unit v "B" "b" "Y"

/-- A fixed absence, an ambiguous pair and a bare directive all have
a specific spelling in the submitted text. -/
inductive FixedError where
  | absent | ambiguous | directive

def beforeError (row : String) (fault : FixedError) :=
  "H(0) = 42\nH(n) = {\nTmp = load('https://katlang.org/fixed-verdicts/a.kat')\n" ++
  "P = { public foo = 1 }\nQ = { public foo = 2 }\nA = " ++ row ++
    match fault with
    | .absent => "\nG() = "
    | .ambiguous => "\nG() = { open P, Q\nA."
    | .directive => "\nG() = A."

def fixedText (row : String) (fault : FixedError) :=
  beforeError row fault ++
    (match fault with
     | .absent => "foo"
     | .ambiguous => "foo }"
     | .directive => "load") ++ "\nn\n}\nH(0)"

def LocatedError (a : Analysis) (cap : Nat) (start width : Nat)
    (issue : reports.detection.Issue) : Prop :=
  a.admission = none ∧
  ∃ site : graph.Site, site.unit = 0#usize ∧ site.span.start.val = start ∧
    site.span.end.val = start + width ∧
    Reporting.Summary a.reports [] [⟨.Detection,some site,.Detection issue,.Error⟩] (min cap 1000)

def Early (a : Analysis) (cap : Nat) (row : String) (fault : FixedError) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧ a.modules.published = false ∧
  ∃ b m id, a.modules.deferred.val = [b] ∧ member a.program b.body "G" m id ∧
    let start := (RustM2.Encoding.units (beforeError row fault)).length
    match fault with
    | .absent => ∃ field, word a.program field "foo" ∧
        LocatedError a cap start 3 (.Undeclared id field none)
    | .ambiguous => ∃ field, word a.program field "foo" ∧
        LocatedError a cap start 3 (.Ambiguous field id)
    | .directive => LocatedError a cap start 4 .UnboundLoad

/-- A module in Y can determine whether Outer acquires foo. It is
outside G's open lookup. The same owner walk serves both spellings. -/
def beforeOwner (row : String) (dot : Bool) :=
  "open P\nP = { public k = { public foo = 1\n0 }\n0 }\nH(0) = 42\nH(n) = {\nA = " ++ row ++
  "\nOuter = {\nY = { open 'https://katlang.org/fixed-verdicts/a.kat'\npublic X = k\n0 }\nG() = " ++
  if dot then "A." else ""

def afterOwner (a b : Analysis) (cap : Nat) (row : String) (dot bound : Bool)
    (id : graph.Instance) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧ a.modules.published = true ∧
  a.admission = some .Admitted ∧ Reporting.Summary a.reports [] [] (min cap 1000) ∧
  b.clause = some id ∧
  ∃ url, b.modules.requests.val = [url] ∧ word b.program url "https://katlang.org/fixed-verdicts/a.kat" ∧
    if bound then
      b.admission = some .Admitted ∧ Reporting.Summary b.reports [] [] (min cap 1000)
    else
      ∃ owner field, ∃ edge : Option graph.Node, word b.program field "foo" ∧ edge.isSome = dot ∧
        LocatedError b cap (RustM2.Encoding.units (beforeOwner row dot)).length 3
          (.Undeclared owner field edge)

/-- A written candidate cannot justify delaying a missing name when
the only other use of that name remains a declared member of P.k. -/
def stableText (row : String) (dot : Bool) :=
  beforeOwner row dot ++ "foo\nG() + P.k.foo\n}\nn\n}\nH(0)"

def StableAbsent (a : Analysis) (cap : Nat) (row : String) (dot : Bool) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧ a.modules.published = false ∧
  ∃ pending outerMember outer gMember body field, ∃ edge : Option graph.Node,
    a.modules.deferred.val = [pending] ∧
    member a.program pending.body "Outer" outerMember outer ∧
    member a.program outer "G" gMember body ∧ word a.program field "foo" ∧
    edge.isSome = dot ∧ LocatedError a cap (RustM2.Encoding.units (beforeOwner row dot)).length 3
      (.Undeclared body field edge)

/-- MOD-10. The providers are in G. Only the owner above G can
gain the name. The two paths differ at their first step. -/
def beforeAmbiguity (row : String) (dot : Bool) :=
  "open P\nP = { public k = { public foo = 1\n0 }\n0 }\nH(0) = 42\nH(n) = {\nA = " ++ row ++
  "\nU = { public foo = 2 }\nV = { public foo = 3 }\nOuter = {\n" ++
  "Y = { open 'https://katlang.org/fixed-verdicts/a.kat'\npublic X = k\n0 }\nG() = { open U, V\n" ++
  if dot then "A." else ""

def ambiguityText (row : String) (dot changeable : Bool) :=
  beforeAmbiguity row dot ++ "foo }\nG() + " ++
  (if changeable then "Y.X" else "P.k") ++ ".foo\n}\nn\n}\nH(0)"

def AmbiguousAt (a : Analysis) (cap : Nat) (row : String) (dot : Bool) : Prop :=
  ∃ field level, word a.program field "foo" ∧
    LocatedError a cap (RustM2.Encoding.units (beforeAmbiguity row dot)).length 3
      (.Ambiguous field level) ∧
    ∃ opened u v, ∃ left : graph.Member, ∃ right,
      a.facts.summaries.val[level.val]? = some opened ∧
      opened.providers.val = [u,v] ∧ u.key ≠ v.key ∧
      a.program.members.val[left.val]? = some right ∧ right.owner = u.key ∧
      right.name = field ∧ right.public = true ∧
      ∃ other : graph.Member, ∃ p, a.program.members.val[other.val]? = some p ∧
        p.owner = v.key ∧ p.name = field ∧ p.public = true

/-- A fixed ambiguity blocks initial admission without a request.
A potentially displaced one leaves the clause available for selection. -/
def AmbiguityTiming (a : Analysis) (cap : Nat)
    (row : String) (dot changeable : Bool) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧ a.provisional = false ∧
  if changeable then
    a.admission = some .Admitted ∧ a.modules.published = true ∧
    Reporting.Summary a.reports [] [] (min cap 1000)
  else a.modules.published = false ∧ AmbiguousAt a cap row dot

def afterAmbiguity (b : Analysis) (cap : Nat) (row : String) (dot supplied : Bool)
    (id : graph.Instance) : Prop :=
  b.clause = some id ∧
  ∃ url, b.modules.requests.val = [url] ∧
    word b.program url "https://katlang.org/fixed-verdicts/a.kat" ∧
    if supplied then
      b.admission = some .Admitted ∧ Reporting.Summary b.reports [] [] (min cap 1000)
    else AmbiguousAt b cap row dot

/-- Families whose support search must finish at the standard budget.
The domain is generated from written declarations alone. Each guard in
the first family reads K(), which never adds a binding. The groups in
the second family share the fixed S, with no inter-group feedback. -/
def supportText (rows : List String) (reverse : Bool) :=
  "Cap(meta op) = op\nId(v) = v\nC(a, *p) = a\nA0 = C + 0\nB(p) = p\nD(z) = z\n" ++
  "X(x) = x\nY(y) = y\nZ(x, y) = x\nK() = 5\nOuter(a) = {\n" ++
  String.intercalate "\n" (if reverse then rows.reverse else rows) ++ "\n0\n}\n0"

def fixedLinks (n : Nat) (keep reverse : Bool) :=
  let ids := (List.range n).map (fun i => "L" ++ toString i)
  let base := ["G = Cap(Id(M + 0)).Algorithm", "H = Cap(Id(J + 0)).Algorithm",
    "J = G.repeat(A0) + B", "N = M + Y"]
  let extra := if keep then ["P = Cap(Id(Q + 0)).Algorithm", "Q = P.repeat(D) + S",
    "U = Cap(Id(V + 0)).Algorithm", "V = P.repeat(A0) + B"] else []
  let reader := "M = G.repeat(Z) + H.repeat(Z) + " ++ (if keep then "U.repeat(Z) + " else "") ++
    "N + X + S"
  let tail := "S = " ++ String.intercalate " + " (ids.map (· ++ ".repeat(K)")) ++ " + 0"
  supportText (base ++ extra ++ [reader] ++
    ids.map (· ++ " = Cap(Id(M + 0)).Algorithm") ++ [tail]) reverse

def groupRows (n : Nat) :=
  "S = 1" :: (List.range n).flatMap (fun i =>
    let k := toString (i + 1)
    ["G" ++ k ++ " = Cap(Id(M" ++ k ++ " + 0)).Algorithm",
     "H" ++ k ++ " = Cap(Id(J" ++ k ++ " + 0)).Algorithm",
     "J" ++ k ++ " = G" ++ k ++ ".repeat(A0) + B",
     "M" ++ k ++ " = G" ++ k ++ ".repeat(Z) + H" ++ k ++ ".repeat(Z) + N" ++ k ++ " + X + S",
     "N" ++ k ++ " = M" ++ k ++ " + Y"])

def settledGroups (n : Nat) (reverse : Bool) :=
  supportText (groupRows n) reverse

/-- A lower contradiction in a counterfactual can arrive before or
after the guards in its reader. The alternative form keeps a second
cycle that gives the group support. -/
def lateGuards (n : Nat) (keep last reverse : Bool) :=
  let ids := (List.range n).map (fun i => "L" ++ toString i)
  let prefixRows := if last then ["E = Cap(Id(1 + 0)).Algorithm"] else []
  let base := ["G = Cap(Id(M + 0)).Algorithm","H = Cap(Id(J + 0)).Algorithm",
    "J = G.repeat(A0) + B"]
  let extra := if keep then ["P = Cap(Id(Q + 0)).Algorithm","Q = P.repeat(D) + S",
    "U = Cap(Id(V + 0)).Algorithm","V = P.repeat(A0) + B"] else []
  let m := "M = G.repeat(Z) + H.repeat(Z) + " ++ (if keep then "U.repeat(Z) + " else "") ++
    "N + X + S"
  let pair := if last then [m,"N = M + Y"] else ["N = M + Y",m]
  let terms := String.intercalate " + " (ids.map (· ++ ".repeat(D)"))
  let suffixRows := if last then ["T = " ++ terms ++ " + M","S = E.repeat(T) + 0"]
    else ["S = T.repeat(K) + 0","T = Cap(Id(R + 0)).Algorithm","R = M + " ++ terms]
  supportText (prefixRows ++ base ++ extra ++ pair ++
    ids.map (· ++ " = Cap(Id(M + 0)).Algorithm") ++ suffixRows) reverse

def passiveReaders (n : Nat) (allGroups reverse : Bool) :=
  let total := String.intercalate " + " ((List.range n).map (fun i => "M" ++ toString (i + 1)))
  supportText (groupRows n ++ [if allGroups then "Total = " ++ total else "R = M1 + 0"]) reverse

inductive SupportCase : String → Bool → Nat → Nat → Prop
  | links {n : Nat} (positive : 1 ≤ n) (bound : n ≤ 40) (keep reverse : Bool) :
      SupportCase (fixedLinks n keep reverse) keep (n + 6) (n + 2)
  | groups {n : Nat} (positive : 1 ≤ n) (bound : n ≤ 30) (reverse : Bool) :
      SupportCase (settledGroups n reverse) false (5 * n) (2 * n)
  | counterfactual {n : Nat} (positive : 1 ≤ n) (bound : n ≤ 40) (keep reverse : Bool) :
      SupportCase (lateGuards n keep false reverse) keep (n + 8) (n + 3)
  | lastRead {n : Nat} (positive : 1 ≤ n) (bound : n ≤ 40) (reverse : Bool) :
      SupportCase (lateGuards n true true reverse) true (n + 8) (n + 3)
  | tail {n : Nat} (positive : 1 ≤ n) (bound : n ≤ 30) (allGroups reverse : Bool) :
      SupportCase (passiveReaders n allGroups reverse) false (5 * n) (2 * n)

def SupportDecision (a : Analysis) (admitBody : Bool) (errors links : Nat) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.selection.finished = true ∧
  a.meter.failure = none ∧
  if admitBody then
    a.admission = some .Admitted ∧ a.reports.errors.val = 0 ∧ a.selection.refusals.val = []
  else
    a.admission = none ∧ a.reports.errors.val = errors ∧
    ∃ r, a.selection.refusals.val = [r] ∧ r.outcome = .Undetermined ∧
      r.equations.val.length = errors ∧ r.links.val.length = links

/-- Marker timing is about the reason, independently of the position
of Grace or the identity of the provider. The nearer provider can
only be displaced by an enclosing owner in the gain case. -/
inductive MarkerScope where
  | gain | stable | farther | nearer | parallel
  deriving DecidableEq

def beforeGrace (kind : MarkerScope) :=
  "open P\nP = { public k = { public foo = 1\n0 }\n0 }\nH(0) = 42\nH(n) = {\n" ++
  "U = { public foo = 2 }\nOuter = {\n" ++
  match kind with
  | .farther => "open 'https://katlang.org/fixed-verdicts/a.kat'\nG() = { open U\n"
  | .nearer => "open U\nG() = { open 'https://katlang.org/fixed-verdicts/a.kat'\n"
  | .parallel => "G() = { open U, 'https://katlang.org/fixed-verdicts/a.kat'\n"
  | .gain | .stable =>
      "Y = { open 'https://katlang.org/fixed-verdicts/a.kat'\npublic X = k\n0 }\nG() = { open U\n"

def graceText (kind : MarkerScope) (prefixMark : Bool) :=
  beforeGrace kind ++ (if prefixMark then "~foo" else "foo~") ++ "\n}\nG()" ++
  (match kind with
   | .gain => " + Y.X.foo"
   | .stable => " + P.k.foo"
   | .farther | .nearer | .parallel => "") ++ "\n}\nn\n}\nH(0)"

def graceModule (kind : MarkerScope) (hit : Bool) :=
  if hit then
    match kind with
    | .gain | .stable => "public k = 5"
    | .farther | .nearer | .parallel => "public foo = 5"
  else "public Other = 5"

def GraceAt (a : Analysis) (cap : Nat) (kind : MarkerScope) (enclosing : Bool) : Prop :=
  ∃ field, word a.program field "foo" ∧
    LocatedError a cap (RustM2.Encoding.units (beforeGrace kind)).length 4
      (.Grace field (if enclosing then .Enclosing else .Opened))

def GraceTiming (a : Analysis) (cap : Nat) (kind : MarkerScope) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧
  if kind = .gain then
    a.admission = some .Admitted ∧ a.modules.published = true ∧
    Reporting.Summary a.reports [] [] (min cap 1000)
  else a.modules.published = false ∧ GraceAt a cap kind false

def afterGrace (b : Analysis) (cap : Nat) (bound : Bool) (id : graph.Instance) : Prop :=
  b.clause = some id ∧ ∃ url, b.modules.requests.val = [url] ∧
    word b.program url "https://katlang.org/fixed-verdicts/a.kat" ∧ GraceAt b cap .gain bound

/-- An intrinsic cannot take its lexical fallback, even when loading
can provide a structural member with the same spelling. -/
def beforeIntrinsic (key : String) (two : Bool) :=
  "H(0) = 42\nH(n) = {\nU = { public " ++ key ++ " = 2 }\nV = { public " ++ key ++
    " = 3 }\nOuter = {\nT = load('https://katlang.org/fixed-verdicts/a.kat')\nG() = " ++
    if two then "{ open U, V\n" else ""

def intrinsicText (key : String) (two : Bool) :=
  beforeIntrinsic key two ++ key ++ (if two then "\n}" else "") ++
    "\nG() + T." ++ key ++ "\n}\nn\n}\nH(0)"

def IntrinsicTiming (a : Analysis) (cap : Nat) (key : String) (two : Bool) : Prop :=
  a.document.diagnostics.errors.val = 0 ∧ a.modules.enabled = true ∧
  a.modules.requests.val = [] ∧ a.modules.splices.val = [] ∧ a.modules.published = false ∧
  ∃ pending m outer n localBody field, a.modules.deferred.val = [pending] ∧
    member a.program pending.body "Outer" m outer ∧ member a.program outer "G" n localBody ∧
    word a.program field key ∧
    LocatedError a cap (RustM2.Encoding.units (beforeIntrinsic key two)).length
      (RustM2.Encoding.units key).length
      (if two then .Ambiguous field localBody else .Undeclared localBody field none)

end RustM4.Required
