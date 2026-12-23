import Relations.Lexical
import Relations.Fragment

/-! The source observation is a partition into significant tokens, comments,
rejected characters and skipped white space. Captured ranges refer to the
original document. An absent diagnostic location is distinct from [n,n).
Number references are in arrival order, including a zero record on refusal. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

inductive Data where
  | plain
  | text (first last : Nat)
  | number (index : Nat)

structure Piece where
  kind : lexer.Kind
  stop : Nat
  payload : Data := .plain
  fault : Option diagnostics.Fault := none
  number : Option (Nat × Nat) := none

def quoted (xs : List U16) (start : Nat) (u : U16) : Piece :=
  let following := xs.drop (start+1)
  let body := raw u following
  let endOfValue := start+1+body.length
  let terminated := closed u following
  let isComment := u.val = 35
  let fault := if isComment then none
    else if u.val = 34 then
      if brace body then some diagnostics.Fault.UnsupportedInterpolation else some .UnsupportedDouble
    else if terminated then none else some .Unterminated
  ⟨if isComment then .Comment else .StringLiteral, endOfValue + terminated.toNat,
    .text (start+1) endOfValue, fault, none⟩

def reservedWord (xs : List U16) (start : Nat) : Piece :=
  let endOfWord := start+1 + ((xs.drop (start+1)).takeWhile part).length
  {kind := keyword ((xs.drop start).take (endOfWord-start)), stop := endOfWord}

def numeral (xs : List U16) (start index : Nat) : Piece :=
  let stop := numberEnd xs start
  let v := Decimal.literal ((xs.drop start).take (stop-start))
  let record := match v with
    | .invalid => (some decimal.Refusal.InvalidDigit, (0,6176))
    | .huge => (some .Overflow, (0,6176))
    | .tiny => (some .Underflow, (0,6176))
    | .finite n q => (none,(n,q))
  ⟨.Number,stop,.number index,record.1.map diagnostics.Fault.Number,some record.2⟩

def one (c : Nat) : lexer.Kind :=
  match c with
  | 43 => .Plus | 45 => .Minus | 42 => .Star | 47 => .Slash | 94 => .Caret
  | 60 => .LessThan | 62 => .GreaterThan | 61 => .Equals
  | 40 => .LParen | 41 => .RParen | 123 => .LBrace | 125 => .RBrace
  | 91 => .LBracket | 93 => .RBracket | 44 => .Comma | 59 => .Semicolon
  | 58 => .Colon | 46 => .Dot | 126 => .Tilde
  | _ => .Bad

def pair (c : Nat) : Option lexer.Kind :=
  match c with
  | 60 => some .LessEqual | 62 => some .GreaterEqual
  | 61 => some .EqualEqual | 33 => some .BangEqual
  | _ => none

def surrogatePair (c : U16) (d : Option U16) : Bool :=
  decide (0xd800 ≤ c.val ∧ c.val ≤ 0xdbff) &&
    d.any (fun v => decide (0xdc00 ≤ v.val ∧ v.val ≤ 0xdfff))

def symbol (i : Nat) (u : U16) (next : Option U16) : Piece :=
  match if next = some 61#u16 then pair u.val else none with
  | some k => {kind := k, stop := i+2}
  | none =>
    let k := one u.val
    match k with
    | .Bad => {kind := k, stop := i+1+(surrogatePair u next).toNat, fault := some .Character}
    | _ => {kind := k, stop := i+1}

def classify (xs : List U16) (i index : Nat) (u : U16) : Piece :=
  if u.val = 35 ∨ u.val = 39 ∨ u.val = 34 then quoted xs i u
  else if decimalDigit u then numeral xs i index
  else if initial u then reservedWord xs i
  else symbol i u xs[i+1]?

def data : lexer.Payload → Data
  | .Plain => .plain
  | .Content span => .text span.start.val span.end.val
  | .Number index => .number index.val

def value (m : decimal.Magnitude) := (m.coefficient.val,m.quantum.val)

structure TokenAt (t : lexer.Token) (i l c : Nat) (p : Piece) : Prop where
  kind : t.kind = p.kind
  start : t.span.start.val = i
  stop : t.span.end.val = p.stop
  line : t.line.val = l
  column : t.column.val = c
  payload : data t.payload = p.payload
  fault : t.fault = p.fault

end RustM3.Lex
