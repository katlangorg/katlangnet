import Generated.KatlangKernel

/-! The numerical judgement starts at the text delimited by the lexer.
It uses lists of decimal digits and naturals. No operation on an extracted
machine or platform float supplies a premise. The sign of a pattern belongs
to the enclosing pattern judgement.

The least quantum is -6176. Write q for quantum + 6176. The maximum q is
12287, and the precision is 34. First choose how many digits must be lost
for *both* constraints. Round just once. The receiver of a rejected literal
retains a zero token and the fault.
-/

namespace RustM3.Decimal

open Aeneas.Std katlang_kernel

/-- Decimal significance with written trailing zeros. -/
def appendDigit (ds : List Nat) (u : Nat) :=
  if u = 48 ∧ ds = [] then [] else ds ++ [u - 48]

structure Parts where
  ds : List Nat := []
  places : Nat := 0
  fraction : Bool := false
  exponent : Bool := false
  negative : Bool := false
  power : Nat := 0

def extend (p : Parts) (u : Nat) : Option Parts :=
  if u = 95 ∨ u = 43 then some p
  else if u = 46 then some {p with fraction := true}
  else if u = 101 then some {p with exponent := true}
  else if u = 45 then some {p with negative := true}
  else if 48 ≤ u ∧ u ≤ 57 then
    if p.exponent then some {p with power := 10 * p.power + (u - 48)}
    else some {p with ds := appendDigit p.ds u, places := p.places + p.fraction.toNat}
  else none

def parts (p : Parts) : List U16 → Option Parts
  | [] => some p
  | u :: us => (extend p u.val).bind fun q => parts q us

/-- The maximal decimal digit span ends before an exponent. -/
def significant (ds : List Nat) : List U16 → List Nat
  | [] => ds
  | u :: us =>
    if u.val = 101 then ds
    else if 48 ≤ u.val ∧ u.val ≤ 57 then significant (appendDigit ds u.val) us
    else significant ds us

def digitsValue (ds : List Nat) : Nat := ds.foldl (fun n d => 10*n + d) 0

def guardDigit (tail : List Nat) : Nat := tail.headD 0

def inexactTail (tail : List Nat) : Bool := tail.tail.any (· != 0)

def increment (n g : Nat) (sticky : Bool) : Prop :=
  g > 5 ∨ g = 5 ∧ (sticky = true ∨ n % 2 = 1)

instance (n g : Nat) (sticky : Bool) : Decidable (increment n g sticky) := by
  unfold increment
  infer_instance

def evenRound (ds : List Nat) (keep : Nat) : Nat :=
  let n := digitsValue (ds.take keep)
  let rest := ds.drop keep
  if increment n (guardDigit rest) (inexactTail rest) then n + 1 else n

inductive Reading where
  | invalid
  | tiny
  | huge
  | finite (coefficient quantum : Nat)

def shift (c q : Nat) : Reading :=
  let expanded := c * 10 ^ (q - 12287)
  if expanded < 10^34 then .finite expanded (min q 12287) else .huge

def normalized (c q : Nat) : Reading :=
  if c = 0 then .tiny
  else if c = 10^34 then shift (10^33) (q+1) else shift c q

def represent (ds : List Nat) (positive negative : Nat) : Reading :=
  if ds = [] then .finite 0 (min (positive - negative) 12287)
  else
    let discard := max (ds.length - 34) (negative - positive)
    if ds.length < discard then .tiny
    else normalized (evenRound ds (ds.length - discard)) (positive + discard - negative)

def magnitude (p : Parts) : Reading :=
  if p.negative then represent p.ds 6176 (p.places + p.power)
  else represent p.ds (6176 + p.power) p.places

def literal (xs : List U16) : Reading :=
  match parts {} xs with
  | none => .invalid
  | some p => magnitude p

def observe : core.result.Result decimal.Magnitude decimal.Refusal → Reading
  | .Err .InvalidDigit => .invalid
  | .Err .Underflow => .tiny
  | .Err .Overflow => .huge
  | .Ok d => .finite d.coefficient.val d.quantum.val

def unscaled (d : decimal.Magnitude) : Nat := d.coefficient.val * 10 ^ d.quantum.val

end RustM3.Decimal
