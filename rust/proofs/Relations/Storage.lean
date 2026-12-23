import Relations.RawSyntax

/-! Read any allocation of the specified ordered syntax. Each alternative
checks the matching constructor, fields and *all* child edges. The root
of a tree and each attachment of a diagnostic use the same arena.
No acyclicity hypothesis is needed for determinacy. Only finite trees
can admit a derivation. -/

namespace RustM3.Storage

open Aeneas.Std katlang_kernel Syntax

inductive Query where
  | node (n : raw.Node)
  | form (f : raw.Form)
  | bundle (b : raw.Bundle)
  | nodes (ns : List raw.Node)
  | optional (b : Option raw.Bundle)
  | chain (c : raw.Chain)
  | links (links : List raw.Link)
  | body (id : raw.Body)
  | declarations (ds : List raw.Declaration)
  | declaration (d : raw.Declaration)
  | branches (cs : List raw.Clause)
  | clause (c : raw.Clause)
  | level (id : raw.Patterns)
  | patterns (ps : List raw.Pattern)
  | pattern (p : raw.Pattern)

inductive Data where
  | term (e : Expression)
  | form (f : Form)
  | rows (es : List Expression)
  | optional (es : Option (List Expression))
  | links (es : List (lexer.Kind × Expression))
  | scope (s : Scope)
  | declaration (d : Declaration)
  | declarations (ds : List Declaration)
  | arm (a : Arm)
  | branches (cs : List Arm)
  | pattern (p : Pattern)
  | patterns (ps : List Pattern)

def location (x : raw.Expr) : Site := ⟨x.span,x.written,x.chain.val⟩

def armHead (c : raw.Clause) (ps : List Pattern) : Head :=
  ⟨ps,c.name,c.head,c.extent,c.recovered,c.public,c.marker⟩

def family (g : raw.Clauses) : Family := ⟨g.grouping,g.public,g.marker⟩

def binding : raw.Binder → NameKind
  | .Fixed => .fixed
  | .Collect s => .collect s
  | .Meta => .metaRef

inductive Reads (t : raw.Tree) : Query → Data → Prop where
  | node {n : raw.Node} {x : raw.Expr} {f} :
    t.nodes.val[n.val]? = some x → Reads t (.form x.form) (.form f) →
    Reads t (.node n) (.term (.mk f (location x)))
  | num {i : lexer.NumberId} : Reads t (.form (.Number i)) (.form (.num i.val))
  | string {s r} : Reads t (.form (.Text s r)) (.form (.string s r))
  | boolean {b} : Reads t (.form (.Boolean b)) (.form (.boolean b))
  | empty : Reads t (.form .Empty) (.form .empty)
  | resolve {s} : Reads t (.form (.Resolve s)) (.form (.resolve s))
  | load : Reads t (.form .Load) (.form .load)
  | placeholder : Reads t (.form .Placeholder) (.form .placeholder)
  | grace {n e} {g : raw.Grace} :
    Reads t (.node n) (.term e) → Reads t (.form (.Grace n g)) (.form (.grace e g.prefix.val g.suffix.val))
  | block {b s} : Reads t (.body b) (.scope s) → Reads t (.form (.Block b)) (.form (.block s))
  | capture {b es} : Reads t (.bundle b) (.rows es) → Reads t (.form (.Capture b)) (.form (.capture es))
  | list {b es} : Reads t (.bundle b) (.rows es) → Reads t (.form (.List b)) (.form (.list es))
  | call {n b f es} :
    Reads t (.node n) (.term f) → Reads t (.bundle b) (.rows es) →
    Reads t (.form (.Call n b)) (.form (.call f es))
  | dot {n s b fb e args f} :
    Reads t (.node n) (.term e) → Reads t (.optional b) (.optional args) →
    Reads t (.node fb) (.term f) → Reads t (.form (.Dot n s b fb)) (.form (.dot e s args f))
  | project {n b e es} :
    Reads t (.node n) (.term e) → Reads t (.bundle b) (.rows es) →
    Reads t (.form (.Select n b)) (.form (.project e es))
  | spread {n e s} : Reads t (.node n) (.term e) →
    Reads t (.form (.Spread n s)) (.form (.spread e s))
  | unary {n op e} :
    Reads t (.node n) (.term e) → Reads t (.form (.Unary op n)) (.form (.unary op e))
  | binary {a b op x y} :
    Reads t (.node a) (.term x) → Reads t (.node b) (.term y) →
    Reads t (.form (.Binary op a b)) (.form (.binary op x y))
  | comparison {n c e es} :
    Reads t (.node n) (.term e) → Reads t (.chain c) (.links es) →
    Reads t (.form (.Comparison n c)) (.form (.comparison e es))
  | bundle {b : raw.Bundle} {v es} :
    t.bundles.val[b.val]? = some v → Reads t (.nodes v.val) (.rows es) →
    Reads t (.bundle b) (.rows es)
  | absent : Reads t (.optional none) (.optional none)
  | present {b es} :
    Reads t (.bundle b) (.rows es) → Reads t (.optional (some b)) (.optional (some es))
  | rows_nil : Reads t (.nodes []) (.rows [])
  | rows_cons {n ns e es} :
    Reads t (.node n) (.term e) → Reads t (.nodes ns) (.rows es) →
    Reads t (.nodes (n::ns)) (.rows (e::es))
  | chain {i : raw.Chain} {v es} :
    t.links.val[i.val]? = some v → Reads t (.links v.val) (.links es) → Reads t (.chain i) (.links es)
  | links_nil : Reads t (.links []) (.links [])
  | links_cons {n op ns e es} :
    Reads t (.node n) (.term e) → Reads t (.links ns) (.links es) →
    Reads t (.links (⟨op,n⟩::ns)) (.links ((op,e)::es))
  | body {b : raw.Body} {s : raw.Scope} {os ds es} :
    t.bodies.val[b.val]? = some s → Reads t (.bundle s.opens) (.rows os) →
    Reads t (.declarations s.declarations.val) (.declarations ds) →
    Reads t (.bundle s.output) (.rows es) → Reads t (.body b) (.scope (.mk os ds es s.written_block))
  | decls_nil : Reads t (.declarations []) (.declarations [])
  | decls_cons {d ds e es} :
    Reads t (.declaration d) (.declaration e) → Reads t (.declarations ds) (.declarations es) →
    Reads t (.declarations (d::ds)) (.declarations (e::es))
  | property {id b vis mark s} : Reads t (.body b) (.scope s) →
    Reads t (.declaration (.Property id b vis mark)) (.declaration (.single id s vis mark))
  | assignment {i j : Usize} {p b ps s} :
    Reads t (.level p) (.patterns ps) → Reads t (.body b) (.scope s) →
    Reads t (.declaration (.Assignment i j p b)) (.declaration (.assignment i.val j.val ps s))
  | group {i : raw.Group} {g : raw.Clauses} {c cs} :
    t.groups.val[i.val]? = some g → Reads t (.branches g.branches.val) (.branches (c::cs)) →
    Reads t (.declaration (.Clauses i)) (.declaration (.clauses (family g) c cs))
  | branches_nil : Reads t (.branches []) (.branches [])
  | branches_cons {c cs e es} :
    Reads t (.clause c) (.arm e) → Reads t (.branches cs) (.branches es) →
    Reads t (.branches (c::cs)) (.branches (e::es))
  | clause {c : raw.Clause} {ps s} :
    Reads t (.level c.parameters) (.patterns ps) → Reads t (.body c.body) (.scope s) →
    Reads t (.clause c) (.arm (.mk (armHead c ps) s))
  | level {i : raw.Patterns} {v ps} :
    t.patterns.val[i.val]? = some v → Reads t (.patterns v.val) (.patterns ps) →
    Reads t (.level i) (.patterns ps)
  | patterns_nil : Reads t (.patterns []) (.patterns [])
  | patterns_cons {p ps r rs} :
    Reads t (.pattern p) (.pattern r) → Reads t (.patterns ps) (.patterns rs) →
    Reads t (.patterns (p::ps)) (.patterns (r::rs))
  | bind {b : raw.Binding} :
    Reads t (.pattern (.Bind b)) (.pattern (.bind b.name (binding b.binder)))
  | hole {i : Usize} : Reads t (.pattern (.Hole i)) (.pattern (.hole i.val))
  | number_pattern {i : lexer.NumberId} {neg s} :
    Reads t (.pattern (.Number i neg s)) (.pattern (.num neg i.val s))
  | string_pattern {txt s} : Reads t (.pattern (.Text txt s)) (.pattern (.string txt s))
  | bool_pattern {b s} : Reads t (.pattern (.Boolean b s)) (.pattern (.boolean b s))
  | seq_pattern {i ps s} : Reads t (.level i) (.patterns ps) →
    Reads t (.pattern (.Sequence i s)) (.pattern (.seq ps s))
  | list_pattern {i ps s} : Reads t (.level i) (.patterns ps) →
    Reads t (.pattern (.List i s)) (.pattern (.list ps s))

end RustM3.Storage
