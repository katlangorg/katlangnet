import Relations.Level

/-! The immediate heads settle arity. This projection retains no name or
literal payload. It is used only for the zero-supply question, never for a
pattern match, lookup, lifting or declaration identity. -/

namespace RustM4.Cardinality

open Aeneas.Std katlang_kernel

def head (p : graph.Pattern) : KatLang.NeedPattern :=
  match p.kind with
  | .Bind b =>
    match b.mode with
    | .Normal => .bind "_" false
    | .Collecting => .bind "_" true
    | .Meta => .metaRef "_"
  | .Sequence _ => .sequence []
  | .List _ => .list []
  | .Unpack _ => .unpack []
  | .Number _ | .Text _ | .Boolean _ => .literal (.litBool false)

def required (ps : List graph.Pattern) : Bool :=
  if RustBinder.Valid (ps.map head) then !(KatLang.needAcceptsCardinality (ps.map head) 0)
  else true

end RustM4.Cardinality
