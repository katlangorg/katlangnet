import Relations.M4.Ownership

/-! A bare row may transfer a matching top-level binding or a genuine
lexical parameter. A property result, even one whose spelling matches
a missing binder, supplies nothing. A local name in the wrong structural
position blocks transfer from an ancestor. -/

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership

abbrev Supply := Option rewrite.Source
abbrev Verdict := rewrite.forward.Verdict

def lexical : Option scope.Declaration → Supply
  | some (.Parameter i b) => some ⟨i,b.capture.mode⟩
  | _ => none

def byName (rows : List Row) (word : KatLang.Ident) (lifted : Supply) : Supply :=
  lifted.or (lexical (judgment rows .Lexical word))

def supply (b : graph.Capture) (r : Row) (rs : List Row) (word : KatLang.Ident)
    (top lifted : Supply) : Verdict :=
  match top with
  | some v => .Reuse v
  | none =>
    if (parameter .Lexical r).isSome then .Missing true else
    match byName (r::rs) word lifted with
    | some v => .Reuse v
    | none =>
      match b.mode with
      | .Collecting => .Omit
      | _ => .Missing false

end RustM4.Forwarding
