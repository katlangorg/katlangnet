import Generated.KatlangKernel

/-! Written names are UTF-16 strings. The parser's two classes of
non-source names have a unit and a serial number. The separation is a
property of the tagged word, independent of how it is looked up. -/

namespace RustM4.Words

open Aeneas.Std katlang_kernel

inductive Word where
  | text (xs : List U16)
  | synthetic (unit : graph.Unit) (serial : Usize) (holder : Bool)

def label : graph.Spelling → Word
  | .Text v => .text v.val
  | .Holder u i => .synthetic u i true
  | .Hole u i => .synthetic u i false

def Spells (t : graph.Names) (i : graph.Name) (value : Word) : Prop :=
  t.words.val[i.val]?.map label = some value

def Embeds (t u : graph.Names) : Prop :=
  ∀ i w, Spells t i w → Spells u i w

def SourceWord (text : Slice U16) (span : source.Span) : Word :=
  .text ((text.val.take span.end.val).drop span.start.val)

def Within (text : Slice U16) (span : source.Span) : Prop :=
  span.start.val ≤ span.end.val ∧ span.end.val ≤ text.val.length

def Identifies (t : graph.Names) : Prop :=
  ∀ i j x y, Spells t i x → Spells t j y → (i = j ↔ x = y)

end RustM4.Words
