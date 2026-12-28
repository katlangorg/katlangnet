import Relations.M4.Registration
import Relations.M4.Spelling

/-! A caller can use an arbitrary handle, including one that a later
operation will allocate. Record the argument and the returned ordinal for
each operation, before judging the resulting graph. A construction error
and an invalid handle at submission are different questions. -/

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

abbrev Item := host.Head × Option source.Span

inductive Request where
  | word (text : Slice U16)
  | expression (e : host.Expr) (span : Option source.Span)
  | rows (values : alloc.vec.Vec graph.Node)
  | patterns (items : Slice Item)
  | level (scope : host.Level)
  | named (scope : host.Level) (names : Slice graph.Name)
  | builtin (b : host.Builtin)
  | algorithm (a : host.Algorithm)

def parent : Request → Option host.Level
  | .level l | .named l _ => some l
  | _ => none

/-- Count a handle and all appended records. The total bounds every
individual arena and every payload list, including unreachable bodies. -/
def charge : Request → Nat
  | .word text => text.val.length + 1
  | .expression (.Compare _ steps) _ => steps.val.length + 1
  | .expression _ _ => 1
  | .rows xs => xs.val.length + 1
  | .patterns ps => ps.val.length + 1
  | .level l => l.declarations.val.length + 1
  | .named l ns => l.declarations.val.length + ns.val.length + 1
  | .builtin _ => 1
  | .algorithm a => a.scope.declarations.val.length +
    (match a.body with | .Conditional xs => xs.val.length | _ => 0) + 1

def size (qs : List Request) := 1 + (qs.map charge).sum

def Room (qs : List Request) : Prop := 16 * size qs + 4 ≤ Usize.max

def location (span : Option source.Span) : Option graph.Site :=
  span.map fun x => ⟨0#usize,x⟩

def infixKind : host.Operator → lexer.Kind
  | .Add => .Plus
  | .Subtract => .Minus
  | .Multiply => .Star
  | .Divide => .Slash
  | .Power => .Caret
  | .Div => .KeywordDiv
  | .Mod => .KeywordMod
  | .And => .KeywordAnd
  | .Or => .KeywordOr
  | .Xor => .KeywordXor

def comparison : host.Comparison → lexer.Kind
  | .Less => .LessThan
  | .Greater => .GreaterThan
  | .LessEqual => .LessEqual
  | .GreaterEqual => .GreaterEqual
  | .Equal => .EqualEqual
  | .Different => .BangEqual

def link (x : host.Comparison × graph.Node) : graph.Link := ⟨comparison x.1,x.2⟩

/-- Keep each operand and each number as submitted. A comparison owns
one fresh chain with its original operand order. -/
def written (chain : graph.Chain) : host.Expr → graph.Term
  | .Number x => .Number x
  | .Text n => .Text n false
  | .Boolean b => .Boolean b
  | .Empty => .Empty
  | .Read n => .Read n
  | .Parameter n => .Parameter n
  | .Block i => .Block i
  | .Capture r => .Capture r
  | .List r => .List r
  | .Call f r => .Call f r
  | .Dot r n f a => .Dot r n none a f
  | .Select x r => .Select x r
  | .Spread x => .Spread x none
  | .Negate x => .Unary .Minus x
  | .Not x => .Unary .KeywordNot x
  | .Binary op x y => .Binary (infixKind op) x y
  | .Compare x _ => .Comparison x chain

def Links (g : graph.Graph) (e : host.Expr) (v : alloc.vec.Vec (alloc.vec.Vec graph.Link)) : Prop :=
  match e with
  | .Compare _ steps => ∃ xs, v.val = g.links.val ++ [xs] ∧ xs.val = steps.val.map link
  | _ => v = g.links

def kind (record : graph.Record) : host.Head → graph.PatternKind
  | .Bind n m => .Bind ⟨record,none,n,m,none,false,0#usize⟩
  | .Sequence p => .Sequence p
  | .List p => .List p
  | .Unpack p => .Unpack p
  | .Number x => .Number x
  | .Text n => .Text n
  | .Boolean b => .Boolean b

def item (record : graph.Record) (p : Item) : graph.Pattern :=
  ⟨kind record p.1,location p.2,location p.2⟩

inductive Formals (id : graph.Patterns) : Nat → List Item → List graph.Pattern → Prop where
  | empty {i} : Formals id i [] []
  | next {i : Usize} {x xs ys} : Formals id (i.val+1) xs ys →
    Formals id i.val (x::xs) (item (.Formal id i) x::ys)

def parameter (n : graph.Name) : Item := (.Bind n .Normal,none)

def Signature (g t : graph.Graph) (id : graph.Patterns) (xs : List Item) : Prop :=
  t = {g with patterns := t.patterns} ∧ id.val = g.patterns.val.length ∧
  ∃ ps, t.patterns.val = g.patterns.val ++ [ps] ∧ Formals id 0 xs ps.val

def Parent (s t : host.Submission) (h : Usize) (l : host.Level) (ns : List graph.Name) : Prop :=
  t = {s with arena := t.arena,parents := t.parents} ∧ h.val = s.parents.val.length ∧
  ∃ ps, t.parents.val = s.parents.val ++ [(l,ps)] ∧ Signature s.arena t.arena ps (ns.map parameter)

end RustM4.Host.Input
