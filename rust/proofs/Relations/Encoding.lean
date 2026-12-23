import Generated.KatlangKernel

namespace RustM2.Encoding

open Aeneas.Std

/-- Standard UTF-16 scalar expansion. The library delegates this step
to str::encode_utf16. The model starts with a sequence of Unicode scalars. -/
def utf16 (c : Char) : List U16 :=
  if small : c.toNat < 65536 then [U16.ofNatCore c.toNat small]
  else
    [U16.ofNatCore (55296 + (c.toNat - 65536) / 1024) (by
        have h : c.toNat.isValidChar := c.valid
        change _ < 65536
        unfold Nat.isValidChar at h
        omega),
     U16.ofNatCore (56320 + (c.toNat - 65536) % 1024) (by change _ < 65536; omega)]

def units (s : String) := s.toList.flatMap utf16

end RustM2.Encoding
