import Relations.RawSyntax
import Relations.Encoding
import KatLang

/-! A group contains one or more complete heads in declaration order.
The live definition starts at conditional branches. Communicating a
body to it requires a lowering relation supplied by elaboration. The
grouping decision is independent of that lowering. -/

namespace RustM3.Clauses

open Aeneas.Std katlang_kernel

mutual
  def eligible : Syntax.Pattern → Bool
    | .bind .. | .hole _ => true
    | .num .. | .string .. | .boolean .. => false
    | .seq ps _ | .list ps _ => allEligible ps
  def allEligible : List Syntax.Pattern → Bool
    | [] => true
    | p::ps => eligible p && allEligible ps
end

def kind : List Syntax.Arm → raw.Grouping
  | [.mk h _] => if allEligible h.parameters then .Ordinary else .Conditional
  | _ => .Conditional

structure Input where
  units : List U16
  numbers : List (Nat × Nat)

def AtName (i : Input) (s : source.Span) (spelling : String) : Prop :=
  s.start.val ≤ s.end.val ∧ s.end.val ≤ i.units.length ∧
  (i.units.take s.end.val).drop s.start.val = RustM2.Encoding.units spelling

/-- Only numerically integral pattern literals have a core counterpart.
A negative zero has the same value as zero for this observation. -/
def AtNumber (i : Input) (record n : Nat) : Prop :=
  ∃ c q, i.numbers[record]? = some (c,q) ∧ c * 10^q = n * 10^6176

/-- Meta binders and recovery holes have no counterpart in Pattern. -/
inductive Matches (i : Input) : List Syntax.Pattern → List KatLang.Pattern → Prop where
  | nil : Matches i [] []
  | fixed {s spelling xs ys} : AtName i s spelling → Matches i xs ys →
    Matches i (.bind s .fixed :: xs) (.bind spelling false :: ys)
  | collect {s a spelling xs ys} : AtName i s spelling → Matches i xs ys →
    Matches i (.bind s (.collect a) :: xs) (.bind spelling true :: ys)
  | integer {neg idx s n xs ys} : AtNumber i idx n → Matches i xs ys →
    Matches i (.num neg idx s :: xs) (.litInt (if neg then -(n : Int) else n) :: ys)
  | string {s loc spelling xs ys} : AtName i s spelling → Matches i xs ys →
    Matches i (.string s loc :: xs) (.litString spelling :: ys)
  | boolean {b s xs ys} : Matches i xs ys →
    Matches i (.boolean b s :: xs) (.litBool b :: ys)
  | seq {s ls bs xs ys} : Matches i ls bs → Matches i xs ys →
    Matches i (.seq ls s :: xs) (.sequenceValue bs :: ys)
  | list {s ls bs xs ys} : Matches i ls bs → Matches i xs ys →
    Matches i (.list ls s :: xs) (.listValue bs :: ys)

/-- A single structural argument retains its own boundary. Only a
single nonstructural pattern occupies the head directly (§ Q-46). -/
def head (ps : List KatLang.Pattern) : KatLang.Pattern :=
  match ps with
  | [.bind x c] => .bind x c
  | [.litInt n] => .litInt n
  | [.litString s] => .litString s
  | [.litBool b] => .litBool b
  | _ => .sequenceValue ps

abbrev Lower := Syntax.Scope → KatLang.Algorithm → Prop

def Branch (i : Input) (lower : Lower) : Syntax.Arm → KatLang.CondBranch → Prop
  | .mk h s, b => h.recovered = false ∧ lower s b.body ∧
    ∃ ps, Matches i h.parameters ps ∧ b.pattern = head ps

def reset (b : KatLang.CondBranch) : KatLang.CondBranch :=
  {b with body := b.body.withParams []}

open KatLang (Algorithm)

inductive Produces : raw.Grouping → List KatLang.CondBranch → Algorithm → Prop where
  | ordinary {b : KatLang.CondBranch} {ps} :
    KatLang.Pattern.plainClauseParameterPatterns? b.pattern = some ps →
    Produces .Ordinary [b] (b.body.withParameterPatterns ps)
  | conditional (bs : List KatLang.CondBranch) :
    Produces .Conditional bs (.conditional (bs.head?.map (fun b => Algorithm.parent b.body) |>.join)
      [] (bs.map reset))

end RustM3.Clauses
