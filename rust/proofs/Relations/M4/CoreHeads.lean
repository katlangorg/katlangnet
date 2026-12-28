import Relations.M4.HeadStorage
import Relations.Storage
import Relations.Clauses
import Relations.Partition

/-! Domain of the core comparison. Booleans are not numbers, and no
hole, meta binder or fractional mathematical value is mapped to a core
pattern. Canonical encoding is required even if the spelling is empty. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel RustM3 Words

def input (t : Slice U16) (d : raw.Document) : Clauses.Input :=
  ⟨t.val,d.numbers.val.map Lex.value⟩

def exactString (t : Slice U16) (s : source.Span) : Prop :=
  Words.Within t s ∧ ∃ x : String, (t.val.take s.end.val).drop s.start.val = RustM2.Encoding.units x

def integral (d : raw.Document) (i : Nat) : Prop :=
  ∃ m, d.numbers.val[i]? = some m ∧ 10^6176 ∣ m.coefficient.val * 10^m.quantum.val

mutual
  def comparable (t : Slice U16) (d : raw.Document) : Syntax.Pattern → Prop
    | .bind _ .metaRef | .hole _ => False
    | .bind s .fixed | .bind s (.collect _) | .string s _ => exactString t s
    | .num _ i _ => integral d i
    | .boolean .. => True
    | .seq xs _ | .list xs _ => complete t d xs
  def complete (t : Slice U16) (d : raw.Document) : List Syntax.Pattern → Prop
    | [] => True
    | p::ps => comparable t d p ∧ complete t d ps
end

/-- Mathematical content of a stored finite literal. A pattern records a
value, whereas the identity comparison of a written declaration observes
the full representation. -/
def Integer (n : graph.Number) (value : Int) : Prop :=
  ∃ s c q, ∃ (j : Nat), Representable c q ∧ FiniteRecord s c q n ∧
    c * 10^q = j * 10^6176 ∧ value = (if s then -(j : Int) else j)

def readsText (g : graph.Graph) (i : graph.Name) (s : String) : Prop :=
  Spells g.names i (.text (RustM2.Encoding.units s))

inductive Decodes (g : graph.Graph) : List graph.Pattern → List KatLang.Pattern → Prop where
  | nil : Decodes g [] []
  | bind {p : graph.Pattern} {b : graph.Capture} {c : Bool} {s xs ys} :
    p.kind = .Bind b → b.hole = false → b.mode = (if c then .Collecting else .Normal) →
    readsText g b.name s → Decodes g xs ys → Decodes g (p::xs) (.bind s c::ys)
  | integer {p : graph.Pattern} {n i xs ys} : p.kind = .Number n → Integer n i →
    Decodes g xs ys → Decodes g (p::xs) (.litInt i::ys)
  | string {p : graph.Pattern} {n s xs ys} : p.kind = .Text n → readsText g n s →
    Decodes g xs ys → Decodes g (p::xs) (.litString s::ys)
  | bool {p : graph.Pattern} {b xs ys} : p.kind = .Boolean b →
    Decodes g xs ys → Decodes g (p::xs) (.litBool b::ys)
  | seq {p : graph.Pattern} {j v bs xs ys} : p.kind = .Sequence j →
    g.patterns.val[j.val]? = some v → Decodes g v.val bs →
    Decodes g xs ys → Decodes g (p::xs) (.sequenceValue bs::ys)
  | list {p : graph.Pattern} {j v bs xs ys} : p.kind = .List j →
    g.patterns.val[j.val]? = some v → Decodes g v.val bs →
    Decodes g xs ys → Decodes g (p::xs) (.listValue bs::ys)

end RustM4.Heads
