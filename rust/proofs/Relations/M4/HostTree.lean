import Relations.M4.CoreView
import Relations.M4.Priority
import Relations.M4.HostRules

/-! The canonical tree that a submitted host graph stands for. A shared
part is read again at every place, so the graph is a compact form of one
finite tree. Nothing here judges the tree: a refused submission has an
image as well.

Some graphs have no image, because a canonical tree cannot state them. A
clause binder marked `meta`, a number that is no integer, a name that is
no Unicode text and a body that waits for its module are such cases. An
algorithm, a property and a supplied level keep their own numbers as
identities, so a shared part has one identity wherever it occurs. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel

/-- The text of a name. -/
def Worded (g : graph.Graph) (word : graph.Name → String) (n : graph.Name) : Prop :=
  Heads.readsText g n (word n)

def mode : graph.Mode → KatLang.ParameterKind
  | .Normal => .normal
  | .Collecting => .collecting
  | .Meta => .metaRef

/-- An ordinary parameter list. It has no literal pattern. -/
inductive Parameters (g : graph.Graph) (word : graph.Name → String) :
    List graph.Pattern → List KatLang.ParameterPattern → Prop where
  | nil : Parameters g word [] []
  | capture {p : graph.Pattern} {b xs ys} : p.kind = .Bind b → b.hole = false →
      Worded g word b.name → Parameters g word xs ys →
      Parameters g word (p::xs) (.capture ⟨word b.name,mode b.mode⟩::ys)
  | sequence {p : graph.Pattern} {j v bs xs ys} : p.kind = .Sequence j →
      g.patterns.val[j.val]? = some v → Parameters g word v.val bs → Parameters g word xs ys →
      Parameters g word (p::xs) (.sequenceValue bs::ys)
  | list {p : graph.Pattern} {j v bs xs ys} : p.kind = .List j →
      g.patterns.val[j.val]? = some v → Parameters g word v.val bs → Parameters g word xs ys →
      Parameters g word (p::xs) (.listValue bs::ys)
  | unpacking {p : graph.Pattern} {j v bs xs ys} : p.kind = .Unpack j →
      g.patterns.val[j.val]? = some v → Parameters g word v.val bs → Parameters g word xs ys →
      Parameters g word (p::xs) (.unpacking bs::ys)

/-- The argument patterns of a clause head. -/
inductive Arguments (g : graph.Graph) (word : graph.Name → String) :
    List graph.Pattern → List KatLang.Pattern → Prop where
  | nil : Arguments g word [] []
  | bind {p : graph.Pattern} {b c xs ys} : p.kind = .Bind b → b.hole = false →
      b.mode = (if c then .Collecting else .Normal) → Worded g word b.name →
      Arguments g word xs ys → Arguments g word (p::xs) (.bind (word b.name) c::ys)
  | integer {p : graph.Pattern} {n i xs ys} : p.kind = .Number n → Heads.Integer n i →
      Arguments g word xs ys → Arguments g word (p::xs) (.litInt i::ys)
  | string {p : graph.Pattern} {n xs ys} : p.kind = .Text n → Worded g word n →
      Arguments g word xs ys → Arguments g word (p::xs) (.litString (word n)::ys)
  | bool {p : graph.Pattern} {b xs ys} : p.kind = .Boolean b →
      Arguments g word xs ys → Arguments g word (p::xs) (.litBool b::ys)
  | sequence {p : graph.Pattern} {j v bs xs ys} : p.kind = .Sequence j →
      g.patterns.val[j.val]? = some v → Arguments g word v.val bs → Arguments g word xs ys →
      Arguments g word (p::xs) (.sequenceValue bs::ys)
  | list {p : graph.Pattern} {j v bs xs ys} : p.kind = .List j →
      g.patterns.val[j.val]? = some v → Arguments g word v.val bs → Arguments g word xs ys →
      Arguments g word (p::xs) (.listValue bs::ys)

/-- The parameter names of a supplied level. -/
inductive Named (g : graph.Graph) (word : graph.Name → String) :
    List graph.Pattern → List KatLang.Ident → Prop where
  | nil : Named g word [] []
  | cons {p : graph.Pattern} {b xs ys} : p.kind = .Bind b → b.hole = false → b.mode = .Normal →
      Worded g word b.name → Named g word xs ys → Named g word (p::xs) (word b.name::ys)

def exposure (word : graph.Name → String) : Option host.Access → KatLang.PropExposure
  | some .Conditional => .localConditional
  | some (.Captured ns _) => .localCapturedAncestorParams (ns.val.map word)
  | _ => .exported

def depths (word : graph.Name → String) :
    Option host.Access → Option (List (KatLang.Ident × Option Nat))
  | some (.Captured _ rs) => rs.map fun v => v.val.map fun r => (word r.name,r.depth.map (·.val))
  | _ => none

/-- The names in the metadata of a property. -/
def Known (g : graph.Graph) (word : graph.Name → String) : Option host.Access → Prop
  | some (.Captured ns rs) => (∀ n ∈ ns.val, Worded g word n) ∧
      ∀ v, rs = some v → ∀ r ∈ v.val, Worded g word r.name
  | _ => True

/-- A property without an entry in the table is exported. -/
def property (word : graph.Name → String) (m : graph.Member) (p : graph.Property)
    (x : Option host.Access) (a : KatLang.Algorithm) : KatLang.PropDef :=
  { «name» := word p.name, alg := a, isPublic := p.public, exposure := exposure word x,
    identity := some (.shared m.val), requiredOwnerDepths := depths word x }

/-- The builtins in the order of their host numbers. -/
def builtins : List KatLang.Builtin :=
  [.ifBuiltin,.whileBuiltin,.repeatBuiltin,.atomsBuiltin,.rangeBuiltin,.filterBuiltin,.mapBuiltin,
    .orderBuiltin,.orderDescBuiltin,.countBuiltin,.containsBuiltin,.firstBuiltin,.lastBuiltin,
    .distinctBuiltin,.takeBuiltin,.skipBuiltin,.minBuiltin,.maxBuiltin,.sumBuiltin,.avgBuiltin,
    .reduceBuiltin,.tickBuiltin]

/-- A stored algorithm that waits for nothing and is no loaded module. -/
structure Whole (g : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) : Prop where
  stored : g.bodies.val[i.val]? = some a
  «local» : a.module = none
  live : a.pending = false

def stamp (a : graph.Algorithm) : Option KatLang.PropertyIdentity := some (.shared a.identity.val)

/-- An empty row list. -/
def Void (g : graph.Graph) (r : graph.Rows) : Prop :=
  ∃ v, g.rows.val[r.val]? = some v ∧ v.val = []

inductive Key where
  | node (i : graph.Node)
  | term (e : graph.Term)
  | bundle (i : graph.Rows)
  | rows (es : List graph.Node)
  | supply (b : Option graph.Rows)
  | chain (c : graph.Chain)
  | links (xs : List graph.Link)
  | body (a : graph.Instance)
  | members (ms : List graph.Member)
  | arms (xs : List graph.Arm)
  | parent (p : Option graph.Parent)

inductive Data where
  | expr (e : KatLang.Expr)
  | rows (es : List KatLang.Expr)
  | supply (es : Option (List KatLang.Expr))
  | links (ls : List KatLang.ComparisonLink)
  | body (a : KatLang.Algorithm)
  | members (ds : List KatLang.PropDef)
  | arms (bs : List KatLang.CondBranch)
  | parent (s : Option KatLang.ScopeCtx)

/-- The tree at one place of the graph. Every premise reads the same
graph, and no canonical tree is an input. -/
inductive View (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String) :
    Key → Data → Prop where
  | node {n : graph.Node} {v e} : g.nodes.val[n.val]? = some v →
      View g acc word (.term v.term) (.expr e) → View g acc word (.node n) (.expr e)
  | number {n i} : Heads.Integer n i → View g acc word (.term (.Number n)) (.expr (.num i))
  | text {n} : Worded g word n →
      View g acc word (.term (.Text n false)) (.expr (.stringLiteral (word n)))
  | bool {b} : View g acc word (.term (.Boolean b)) (.expr (.boolLiteral b))
  | empty : View g acc word (.term .Empty) (.expr .emptySequence)
  | read {n} : Worded g word n → View g acc word (.term (.Read n)) (.expr (.resolve (word n)))
  | parameter {n} : Worded g word n →
      View g acc word (.term (.Parameter n)) (.expr (.param (word n)))
  | block {i a} : View g acc word (.body i) (.body a) →
      View g acc word (.term (.Block i)) (.expr (.algorithmExpr a))
  | capture {b es} : View g acc word (.bundle b) (.rows es) →
      View g acc word (.term (.Capture b)) (.expr (.capture es))
  | list {b es} : View g acc word (.bundle b) (.rows es) →
      View g acc word (.term (.List b)) (.expr (.listLiteral es))
  | call {i b f es} : View g acc word (.node i) (.expr f) → View g acc word (.bundle b) (.rows es) →
      View g acc word (.term (.Call i b)) (.expr (.call f es))
  | dot {i n site b j f alt args} : Worded g word n → View g acc word (.node i) (.expr f) →
      View g acc word (.node j) (.expr alt) → View g acc word (.supply b) (.supply args) →
      View g acc word (.term (.Dot i n site b j)) (.expr (.dotMember f (word n) alt args))
  | project {i b e xs} : View g acc word (.node i) (.expr e) →
      View g acc word (.bundle b) (.rows xs) →
      View g acc word (.term (.Select i b)) (.expr (.index e xs))
  | spread {i s e} : View g acc word (.node i) (.expr e) →
      View g acc word (.term (.Spread i s)) (.expr (.sequenceSpread e))
  | unary {k i op e} : CoreView.Unary k op → View g acc word (.node i) (.expr e) →
      View g acc word (.term (.Unary k i)) (.expr (.unary op e))
  | binary {k i j op a b} : CoreView.Binary k op → View g acc word (.node i) (.expr a) →
      View g acc word (.node j) (.expr b) →
      View g acc word (.term (.Binary k i j)) (.expr (.binary op a b))
  | comparison {i c e ls} : View g acc word (.node i) (.expr e) →
      View g acc word (.chain c) (.links ls) →
      View g acc word (.term (.Comparison i c)) (.expr (.comparison e ls))
  | absent : View g acc word (.supply none) (.supply none)
  | present {b es} : View g acc word (.bundle b) (.rows es) →
      View g acc word (.supply (some b)) (.supply (some es))
  | bundle {i : graph.Rows} {v es} : g.rows.val[i.val]? = some v →
      View g acc word (.rows v.val) (.rows es) → View g acc word (.bundle i) (.rows es)
  | nil : View g acc word (.rows []) (.rows [])
  | cons {i is' e es} : View g acc word (.node i) (.expr e) → View g acc word (.rows is') (.rows es) →
      View g acc word (.rows (i::is')) (.rows (e::es))
  | chain {i : graph.Chain} {v ls} : g.links.val[i.val]? = some v →
      View g acc word (.links v.val) (.links ls) → View g acc word (.chain i) (.links ls)
  | links_nil : View g acc word (.links []) (.links [])
  | links_cons {x : graph.Link} {xs op e ls} : CoreView.Compare x.op op →
      View g acc word (.node x.operand) (.expr e) → View g acc word (.links xs) (.links ls) →
      View g acc word (.links (x::xs)) (.links (⟨op,e⟩::ls))
  | ordinary {i : graph.Instance} {a w v ps os ds es s} : Whole g i a →
      HostRules.signed a.kind = some w → g.patterns.val[a.parameters.val]? = some v →
      Parameters g word v.val ps → View g acc word (.bundle a.opens) (.rows os) →
      View g acc word (.members a.properties.val) (.members ds) →
      View g acc word (.bundle a.output) (.rows es) → View g acc word (.parent a.parent) (.parent s) →
      View g acc word (.body i) (.body (.mk s ps os ds es (stamp a)))
  | family {i : graph.Instance} {a os bs s} : Whole g i a → a.kind = .Family →
      a.properties.val = [] → Void g a.output → View g acc word (.bundle a.opens) (.rows os) →
      View g acc word (.arms a.arms.val) (.arms bs) → View g acc word (.parent a.parent) (.parent s) →
      View g acc word (.body i) (.body (.conditional s os bs (stamp a)))
  | «alias» {i : graph.Instance} {a t r b os ds e s} : Whole g i a → a.kind = .Alias t r b →
      View g acc word (.bundle a.opens) (.rows os) →
      View g acc word (.members a.properties.val) (.members ds) →
      View g acc word (.node t) (.expr e) → View g acc word (.parent a.parent) (.parent s) →
      View g acc word (.body i) (.body (.alias s os ds e (stamp a) r))
  | native {i : graph.Instance} {a c b} : Whole g i a → a.kind = .Native c →
      a.properties.val = [] → a.parent = none → Void g a.opens → Void g a.output →
      (∃ v, g.patterns.val[a.parameters.val]? = some v) → builtins[a.identity.val]? = some b →
      View g acc word (.body i) (.body (.builtin b))
  | members_nil : View g acc word (.members []) (.members [])
  | members_cons {m : graph.Member} {ms p a ds} : g.members.val[m.val]? = some p →
      Worded g word p.name → Known g word acc[m.val]? → View g acc word (.body p.body) (.body a) →
      View g acc word (.members ms) (.members ds) →
      View g acc word (.members (m::ms)) (.members (property word m p acc[m.val]? a::ds))
  | arms_nil : View g acc word (.arms []) (.arms [])
  | arms_cons {x : graph.Arm} {v ps a xs bs} : g.patterns.val[x.patterns.val]? = some v →
      Arguments g word v.val ps → View g acc word (.body x.body) (.body a) →
      View g acc word (.arms xs) (.arms bs) →
      View g acc word (.arms (x::xs)) (.arms (⟨RustM3.Clauses.head ps,a⟩::bs))
  | root : View g acc word (.parent none) (.parent none)
  | level {q : graph.Parent} {v a ps xs os ds s} : g.levels.val[q.val]? = some v →
      v.token = some q → v.activation = none → Whole g v.view a → a.kind = .Written →
      g.patterns.val[a.parameters.val]? = some ps → Named g word ps.val xs → Void g a.output →
      View g acc word (.bundle a.opens) (.rows os) →
      View g acc word (.members a.properties.val) (.members ds) →
      View g acc word (.parent a.parent) (.parent s) →
      View g acc word (.parent (some q))
        (.parent (some (.mk s xs os ds [] [] none (some (.host q.val)))))

/-- The canonical program of a submission. -/
inductive Program (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String) :
    host.Entry → Admit.Stage → Prop where
  | expression {n e} : View g acc word (.node n) (.expr e) →
      Program g acc word (.Expression n) (.program e)
  | algorithm {i a} : View g acc word (.body i) (.body a) →
      Program g acc word (.Algorithm i) (.algorithm a "conditional")

/-- The labels of a refusal. A name is its text, and an alias target is
printed as the canonical model prints it, in full or in its short form. -/
structure Renders (g : graph.Graph) (acc : List host.Access) (l : Admit.Labels) : Prop where
  full : ∀ n e, View g acc l.word (.node n) (.expr e) → l.target n = KatLang.openExprName e
  short : ∀ n e, View g acc l.word (.node n) (.expr e) →
    l.brief n = KatLang.aliasDeclarationTargetName e

end RustM4.HostTree
