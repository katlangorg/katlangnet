import Proofs.M4.MeterTransfer

/-! Strict progress for a computation beginning with a significant
token. The remaining operations need only preserve the two cursors. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Journal (Read Keeps)
variable {α β : Type}

def happened (a b : Journal.Stamp) :=
  a.index + recovered a < b.index + recovered b

abbrev Brisk (r : reader.Reader) {α : Type} [Read α] (m : Result α) :=
  Returns (fun u => happened (stamp r) (Read.get u)) m

theorem after [Read α] [Read β] {m : Result α} {k : α → Result β}
    (first : Brisk r m) (tail : ∀ u, Keeps (Read.get u) (k u)) :
    Brisk r (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have move := tail u v step
  exact Nat.lt_of_lt_of_le (first u call) (Nat.add_le_add move.index (recovered_le move))

theorem strict {token} (ok : Journal.OnTape w (stamp r))
    (read : reader.Reader.current r = .ok token) (live : token.kind ≠ .EndOfFile) :
    Brisk r (reader.Reader.advance r) := by
  rintro ⟨_,_⟩ get
  exact advance ok read live get

theorem tick {token} [Read β] {k : lexer.Token × reader.Reader → Result β}
    (ok : Journal.OnTape w (stamp r))
    (read : reader.Reader.current r = .ok token) (live : token.kind ≠ .EndOfFile)
    (tail : ∀ t v, Keeps (stamp v) (k (t,v))) :
    Brisk r (Aeneas.Std.bind (reader.Reader.advance r) k) :=
  after (strict ok read live) (fun ⟨_,_⟩ => tail _ _)

theorem still {t} (move : Tracked (stamp r) (stamp v)) (equal : clock v = clock r)
    (read : reader.Reader.current r = .ok t) : reader.Reader.current v = .ok t := by
  have tape : v.tape = r.tape := move.tape
  rw [reader.Reader.current,tape,same_index move equal]
  exact read

theorem token_is {t k} (yes : lexer.Token.is t k = .ok true) : t.kind = k := by
  simpa [Layout.sameKind] using yes

theorem token_not {t k} (no : lexer.Token.is t k = .ok false) : t.kind ≠ k := by
  simpa [Layout.sameKind] using no

end RustM4.ParserRoom.Meter
