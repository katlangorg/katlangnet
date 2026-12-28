import Relations.M4.CoreHeads
import Relations.M4.Families

/-! A structural observation at the clause-classification boundary.
Names are observed before ownership, forwarding and marker rewrites.
This is not a relation on fully elaborated programs. In particular a
binder reference is still a written name. Bindings and sites are stored
separately. A user body contributes its opens, members and rows to the
clause. The branch head, not the body, contributes parameters. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel

inductive Unary : lexer.Kind → KatLang.UnaryOp → Prop where
  | neg : Unary .Minus .minus
  | logical : Unary .KeywordNot .not

inductive Binary : lexer.Kind → KatLang.BinaryOp → Prop where
  | add : Binary .Plus .add
  | sub : Binary .Minus .sub
  | mul : Binary .Star .mul
  | div : Binary .Slash .div
  | idiv : Binary .KeywordDiv .idiv
  | mod : Binary .KeywordMod .mod
  | pow : Binary .Caret .pow
  | and : Binary .KeywordAnd .and
  | or : Binary .KeywordOr .or
  | xor : Binary .KeywordXor .xor

inductive Compare : lexer.Kind → KatLang.ComparisonOp → Prop where
  | lt : Compare .LessThan .lt
  | gt : Compare .GreaterThan .gt
  | le : Compare .LessEqual .le
  | ge : Compare .GreaterEqual .ge
  | eq : Compare .EqualEqual .eq
  | ne : Compare .BangEqual .ne

inductive Key where
  | node (i : graph.Node)
  | term (e : graph.Term)
  | bundle (i : graph.Rows)
  | rows (es : List graph.Node)
  | option (b : Option graph.Rows)
  | chain (c : graph.Chain)
  | links (xs : List graph.Link)
  | body (a : graph.Instance)
  | member (m : graph.Member)
  | members (ms : List graph.Member)
  | arm (a : graph.Arm)
  | arms (xs : List graph.Arm)

inductive Data where
  | term (e : KatLang.Expr)
  | rows (es : List KatLang.Expr)
  | option (es : Option (List KatLang.Expr))
  | links (ls : List KatLang.ComparisonLink)
  | body (a : KatLang.Algorithm)
  | member (p : KatLang.PropDef)
  | members (ds : List KatLang.PropDef)
  | arm (a : KatLang.CondBranch)
  | arms (bs : List KatLang.CondBranch)

/-- A property without a written head and a block expression both use an
inference slot. A branch shell by itself has no such restriction, because
its parameter list is supplied by the enclosing head. -/
def Plain (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ a.kind = .Inferred ∧
    a.parameters = 0#usize ∧ a.arms.val = []

def GroupLayout (g : graph.Graph) (id : graph.Instance) (a : graph.Algorithm) : Prop :=
  (a.kind = .Written ∧ ∃ x, a.arms.val = [x] ∧ x.body = id ∧ x.patterns = a.parameters) ∨
  (a.kind = .Family ∧ a.parameters = 0#usize ∧ a.arms.val ≠ [] ∧
    ∀ x ∈ a.arms.val, x.body ≠ id ∧
      ∃ b, g.bodies.val[x.body.val]? = some b ∧ b.kind = .Branch)

/-- Read only the graph. Every recursive premise selects children and
literal records from that same graph. No syntax tree is an input. -/
inductive View (g : graph.Graph) : Key → Data → Prop where
  | node {n : graph.Node} {v e} : g.nodes.val[n.val]? = some v →
    View g (.term v.term) (.term e) → View g (.node n) (.term e)
  | number {n i} : Heads.Integer n i → View g (.term (.Number n)) (.term (.num i))
  | text {n s} : Heads.readsText g n s → View g (.term (.Text n false)) (.term (.stringLiteral s))
  | bool {b} : View g (.term (.Boolean b)) (.term (.boolLiteral b))
  | empty : View g (.term .Empty) (.term .emptySequence)
  | read {n s} : Heads.readsText g n s → View g (.term (.Read n)) (.term (.resolve s))
  | block {i a} : Plain g i → View g (.body i) (.body a) →
    View g (.term (.Block i)) (.term (.algorithmExpr a))
  | capture {b es} : View g (.bundle b) (.rows es) → View g (.term (.Capture b)) (.term (.capture es))
  | list {b es} : View g (.bundle b) (.rows es) → View g (.term (.List b)) (.term (.listLiteral es))
  | call {i b f es} : View g (.node i) (.term f) → View g (.bundle b) (.rows es) →
    View g (.term (.Call i b)) (.term (.call f es))
  | dot {i n site b j f s args alt} : View g (.node i) (.term f) → Heads.readsText g n s →
    View g (.option b) (.option args) → View g (.node j) (.term alt) →
    View g (.term (.Dot i n site b j)) (.term (.dotMember f s alt args))
  | project {i b e xs} : View g (.node i) (.term e) → View g (.bundle b) (.rows xs) →
    View g (.term (.Select i b)) (.term (.index e xs))
  | spread {i s e} : View g (.node i) (.term e) →
    View g (.term (.Spread i s)) (.term (.sequenceSpread e))
  | unary {k i op e} : Unary k op → View g (.node i) (.term e) →
    View g (.term (.Unary k i)) (.term (.unary op e))
  | binary {k i j op a b} : Binary k op → View g (.node i) (.term a) → View g (.node j) (.term b) →
    View g (.term (.Binary k i j)) (.term (.binary op a b))
  | comparison {i c e ls} : View g (.node i) (.term e) → View g (.chain c) (.links ls) →
    View g (.term (.Comparison i c)) (.term (.comparison e ls))
  | absent : View g (.option none) (.option none)
  | present {b es} : View g (.bundle b) (.rows es) → View g (.option (some b)) (.option (some es))
  | bundle {i : graph.Rows} {v es} : g.rows.val[i.val]? = some v →
    View g (.rows v.val) (.rows es) → View g (.bundle i) (.rows es)
  | nil : View g (.rows []) (.rows [])
  | cons {i is' e es} : View g (.node i) (.term e) → View g (.rows is') (.rows es) →
    View g (.rows (i::is')) (.rows (e::es))
  | chain {i : graph.Chain} {v ls} : g.links.val[i.val]? = some v →
    View g (.links v.val) (.links ls) → View g (.chain i) (.links ls)
  | links_nil : View g (.links []) (.links [])
  | links_cons {x : graph.Link} {xs op e ls} : Compare x.op op → View g (.node x.operand) (.term e) →
    View g (.links xs) (.links ls) → View g (.links (x::xs)) (.links (⟨op,e⟩::ls))
  | body {i : graph.Instance} {a os ds es} : g.bodies.val[i.val]? = some a →
    View g (.bundle a.opens) (.rows os) → View g (.members a.properties.val) (.members ds) →
    View g (.bundle a.output) (.rows es) →
    View g (.body i) (.body (.mk none [] os ds es none))
  | members_nil : View g (.members []) (.members [])
  | members_cons {m ms d ds} : View g (.member m) (.member d) → View g (.members ms) (.members ds) →
    View g (.members (m::ms)) (.members (d::ds))
  | property {m : graph.Member} {p s a} : g.members.val[m.val]? = some p →
    Heads.readsText g p.name s → Plain g p.body → View g (.body p.body) (.body a) →
    View g (.member m) (.member { «name» := s, alg := a, isPublic := p.public })
  | family {m : graph.Member} {p a s bs} : g.members.val[m.val]? = some p →
    Heads.readsText g p.name s → g.bodies.val[p.body.val]? = some a →
    GroupLayout g p.body a → View g (.arms a.arms.val) (.arms bs) →
    View g (.member m) (.member { «name» := s, alg := KatLang.Algorithm.elaborateClauseGroup bs, isPublic := p.public })
  | arm {x : graph.Arm} {v ps a} : x.recovered = false →
    g.patterns.val[x.patterns.val]? = some v → Heads.Decodes g v.val ps →
    View g (.body x.body) (.body a) →
    View g (.arm x) (.arm ⟨RustM3.Clauses.head ps,a⟩)
  | arms_nil : View g (.arms []) (.arms [])
  | arms_cons {x xs b bs} : View g (.arm x) (.arm b) → View g (.arms xs) (.arms bs) →
    View g (.arms (x::xs)) (.arms (b::bs))

end RustM4.CoreView
