import Relations.Decimal

/-! Supplemental source grammar. Text is a list of UTF-16 *units*.
Here and below the extracted enums name data alternatives. UCD boundaries
are trusted input. Decisions use mathematical indices, lists and the
Unicode interval interpretation. -/

namespace RustM3

open Aeneas.Std katlang_kernel

def rank (cuts : List U16) (u : U16) :=
  cuts.findIdx (fun v => decide (u.val < v.val))

def included (cuts : List U16) (u : U16) : Bool := decide (rank cuts u % 2 = 1)

def initial (u : U16) : Bool :=
  if u.val < 128 then decide ((65 ≤ u.val ∧ u.val ≤ 90) ∨ (97 ≤ u.val ∧ u.val ≤ 122) ∨ u.val = 95)
  else included unicode.data.LETTERS.val u

def decimalDigit (u : U16) : Bool :=
  if u.val < 128 then decide (48 ≤ u.val ∧ u.val ≤ 57)
  else included unicode.data.DIGITS.val u

namespace Lex

def part (u : U16) : Bool := initial u || decimalDigit u

def keyword (word : List U16) : lexer.Kind :=
  let codes := word.map UScalar.val
  if codes = "div".toList.map Char.toNat then .KeywordDiv
  else if codes = "mod".toList.map Char.toNat then .KeywordMod
  else if codes = "and".toList.map Char.toNat then .KeywordAnd
  else if codes = "or".toList.map Char.toNat then .KeywordOr
  else if codes = "xor".toList.map Char.toNat then .KeywordXor
  else if codes = "not".toList.map Char.toNat then .KeywordNot
  else if codes = "public".toList.map Char.toNat then .KeywordPublic
  else if codes = "open".toList.map Char.toNat then .KeywordOpen
  else if codes = "true".toList.map Char.toNat then .KeywordTrue
  else if codes = "false".toList.map Char.toNat then .KeywordFalse
  else .Identifier

/-- After a first digit a separator belongs to the number exactly if
a further digit is reachable through separators alone. The judgement
depends on the suffix, never on a saved machine cursor. -/
def continuation : List U16 → Nat
  | [] => 0
  | u :: us =>
    if decimalDigit u || (u.val == 95 && continuation us != 0)
    then continuation us + 1 else 0

def digits (xs : List U16) (first : Nat) :=
  first + 1 + continuation (xs.drop (first+1))

def digitAt (xs : List U16) (i : Nat) := (xs[i]?).any decimalDigit

def fraction (xs : List U16) (stop : Nat) : Nat :=
  if xs[stop]? = some 46#u16 ∧ digitAt xs (stop+1)
  then digits xs (stop+1) else stop

def exponent (xs : List U16) (stop : Nat) : Nat :=
  let i := if xs[stop+1]? = some 43#u16 ∨ xs[stop+1]? = some 45#u16 then stop+2 else stop+1
  if xs[stop]? = some 101#u16 ∧ digitAt xs i then digits xs i else stop

def numberEnd (xs : List U16) (first : Nat) := exponent xs (fraction xs (digits xs first))

def rawChar (opener u : U16) : Bool :=
  decide (u.val ≠ 10 ∧ u.val ≠ 13 ∧ (opener.val = 35 ∨ u ≠ opener))

def raw (opener : U16) (xs : List U16) := xs.takeWhile (rawChar opener)

def closed (opener : U16) (xs : List U16) : Bool :=
  decide (opener.val ≠ 35 ∧ opener.val ≠ 10 ∧ opener.val ≠ 13 ∧ xs[(raw opener xs).length]? = some opener)

def brace (body : List U16) : Bool := body.any (fun u => u.val == 123)

end Lex
end RustM3
