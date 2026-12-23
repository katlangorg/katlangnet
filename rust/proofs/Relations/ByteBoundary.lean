import Relations.Encoding

/-! A byte offset exists precisely at a complete Unicode scalar prefix
of a source within the byte mapper's contract. This relation includes
ill-formed unit input, at the lower interface. -/

namespace RustM3

open Aeneas.Std katlang_kernel

def BoundaryAt (text : Slice U16) (i b : Usize) : Prop :=
  text.val.length ≤ 2097152 ∧ i.val ≤ text.val.length ∧
  ∃ cs : List Char, text.val.take i.val = cs.flatMap RustM2.Encoding.utf16 ∧
    b.val = (String.ofList cs).utf8ByteSize

def ByteMap : Prop :=
  ∀ text i, ∃ out, source.byte_offset text i = .ok out ∧
    ∀ b, out = some b ↔ BoundaryAt text i b

end RustM3
