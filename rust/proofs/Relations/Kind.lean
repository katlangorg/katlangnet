import Generated.KatlangKernel

/-! Equality of the token alphabet is independent of its bit encoding. -/
namespace RustM3.Layout

open katlang_kernel.lexer

deriving instance DecidableEq for Kind

end RustM3.Layout
