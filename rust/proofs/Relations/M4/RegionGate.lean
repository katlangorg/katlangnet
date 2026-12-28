import Generated.KatlangKernel

/-! A refusal belongs to one unit. Slot zero is the eager unit. Each
nonempty interval blocks only its own region. A limit stops the rewrite
at the first pending unit without a completed selection. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

def blocked (s : signature.Selection) (unit : Usize) : Bool :=
  match s.ranges.val[unit.val]? with
  | some (some (_,first,last)) => first != last
  | _ => s.interrupted.isSome

end RustM4.Lifting
