import Proofs.M4.ExpressionStart

/-! Ordinary calls require an argument bundle. A dot can omit it.
For a spread receiver the parser allocates a fresh bundle and appends
the tail after the receiver. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem complete_call {s args pos} (ok : Safe w d p)
    (run : Parser.complete_call p s args pos = .ok q)
    (nameOk : SupplyName w.text s)
    (small : ∀ i, args = some i → i.val < Usize.max) : Safe w d q := by
  rw [Parser.complete_call.eq_def] at run
  cases s with
  | Call =>
    cases args with
    | none => simp at run
    | some i =>
      obtain ⟨_,_,run⟩ := returned run
      exact ok.chained run (small i rfl)
  | Member =>
    obtain ⟨_,_,run⟩ := returned run
    exact ok.chained run ⟨nameOk,small⟩
  | SpreadReceiver =>
    obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨a,append,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨first,space⟩ := ok.entries.bundle alloc
    have mid := first.put put
    have final : Entries w.text d a := by
      cases args
      · cases Result.ok_injective append;exact mid
      exact mid.extend append
    exact (ok.arena final).chained run space

theorem close_body {what body start} (ok : Safe w d p)
    (run : Parser.close_body p what body start = .ok q)
    (valid : DelimitedName w.text what) : Safe w d q := by
  rw [Parser.close_body] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨r,finish,run⟩ := returned run
  have state := ok.input (ok.tape.finish finish)
  obtain ⟨opening,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases what with
  | Group =>
    obtain ⟨⟨_,_⟩,group,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ok.numbers,state.tape,ok.entries.group group,ok.frames⟩
  | Block => exact state.emit run trivial
  | Arguments s =>
    obtain ⟨declares,_,run⟩ := returned run
    obtain ⟨⟨a,i⟩,supply,run⟩ := returned run
    have facts : Entries w.text d a ∧ i.val < Usize.max := by
      cases declares
      · obtain ⟨_,get,supply⟩ := returned supply
        cases Result.ok_injective supply
        exact ⟨ok.entries,(ok.entries.scope get).2⟩
      obtain ⟨⟨_,_⟩,make,supply⟩ := returned supply
      obtain ⟨⟨_,_⟩,alloc,supply⟩ := returned supply
      obtain ⟨_,put,supply⟩ := returned supply
      cases Result.ok_injective supply
      obtain ⟨mid,small⟩ := (ok.entries.emit make trivial).bundle alloc
      exact ⟨mid.put put,small⟩
    change Parser.complete_call {p with input := r, tree := a} s (some i) opening.span = .ok q at run
    apply (state.arena facts.1).complete_call run valid
    intro j eq
    cases eq
    exact facts.2
  | Trailing =>
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨mid,small⟩ := (ok.entries.emit make trivial).bundle alloc
    apply (state.arena (mid.put put)).complete_call run valid
    intro j eq
    cases eq
    exact small

theorem close_brackets {lhs start} {items : raw.Bundle} (ok : Safe w d p)
    (run : Parser.close_brackets p lhs items start = .ok q)
    (small : items.val < Usize.max) : Safe w d q := by
  rw [Parser.close_brackets] at run
  obtain ⟨_,finish,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have state := ok.input (ok.tape.finish finish)
  cases lhs
  · obtain ⟨_,_,run⟩ := returned run
    exact state.emit run small
  obtain ⟨_,_,run⟩ := returned run
  exact state.chained run small

theorem retired {n pos} (ok : Safe w d p)
    (run : Parser.retired p n pos = .ok q) : Safe w d q := by
  rw [Parser.retired] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,err,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨mid,small⟩ := ok.entries.bundle alloc
  exact ((ok.input (ok.tape.error err)).arena (mid.put put)).chained run small

end RustM4.ParserRoom.Safe
