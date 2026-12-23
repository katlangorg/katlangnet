import Relations.Partition

/-! A source judgement consumes all units, including those absent from
the language token stream. LF is its own production. CR belongs to the
horizontal class but advances no column. No production can end early. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

def issues (t : lexer.Token) : List diagnostics.Diagnostic :=
  match t.fault with
  | none => []
  | some fault => [⟨.Lexical fault,some t.span,.Error⟩]

def eofAt (i : Nat) : Piece := {kind := .EndOfFile, stop := i}

inductive Spells (xs : List U16) :
    Nat → Nat → Nat → Nat →
    List lexer.Token → List (Nat × Nat) → List diagnostics.Diagnostic → Prop where
  | eof {line col n t} :
    TokenAt t xs.length line col (eofAt xs.length) →
    Spells xs xs.length line col n [t] [] []
  | lf {i line col n ts ns ds} :
    xs[i]? = some 10#u16 → Spells xs (i+1) (line+1) 1 n ts ns ds →
    Spells xs i line col n ts ns ds
  | space {i line col n u ts ns ds} :
    xs[i]? = some u → RustM2.horizontal u.val →
    Spells xs (i+1) line (if u.val = 13 then col else col+1) n ts ns ds →
    Spells xs i line col n ts ns ds
  | token {i line col n u t ts ns ds} :
    xs[i]? = some u → u.val ≠ 10 → ¬RustM2.horizontal u.val →
    TokenAt t i line col (classify xs i n u) →
    i < t.span.end.val → t.span.end.val ≤ xs.length →
    Spells xs t.span.end.val line (col + (t.span.end.val - i))
      (n + (classify xs i n u).number.toList.length) ts ns ds →
    Spells xs i line col n (t::ts) ((classify xs i n u).number.toList ++ ns) (issues t ++ ds)

/-- Before diagnostic truncation. Source limits have no location and no tokens. -/
def Document (input : Slice U16) (ts : List lexer.Token) (ns : List (Nat × Nat))
    (ds : List diagnostics.Diagnostic) : Prop :=
  if input.val.length ≤ 2097152 then Spells input.val 0 1 1 0 ts ns ds
  else ts = [] ∧ ns = [] ∧ ds = [⟨.SourceLength (Slice.len input),none,.Error⟩]

end RustM3.Lex
