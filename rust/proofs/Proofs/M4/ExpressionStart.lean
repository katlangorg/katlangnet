import Proofs.M4.PatternItem

/-! Entering groups and lists allocates their raw offsets before
scheduling their callbacks. Depth rejection retains the old arena. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.expression

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem arena {a} (ok : Safe w d p) (inside : Entries w.text d a) :
    Safe w d {p with tree := a} := ⟨ok.numbers,ok.tape,inside,ok.frames⟩

theorem emit {f pos n} (ok : Safe w d p)
    (call : Parser.yield_node p f pos n = .ok q)
    (valid : Argument w.text d f) : Safe w d q := by
  rw [Parser.yield_node] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.numbers,ok.tape,ok.entries.emit make valid,ok.frames⟩

theorem placeholder {pos} (ok : Safe w d p)
    (call : Parser.placeholder p pos = .ok q) : Safe w d q := by
  rw [Parser.placeholder] at call
  exact ok.emit call trivial

theorem after_token {t} (ok : Safe w d p)
    (call : Parser.after_token p t = .ok q) : Safe w d q := by
  rw [Parser.after_token] at call
  exact ok.placeholder call

theorem chained {f left depth op} (ok : Safe w d p)
    (run : Parser.chained p f left depth op = .ok q)
    (valid : Argument w.text d f) : Safe w d q := by
  rw [Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,reject,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.input (ok.tape.reject reject)
  obtain ⟨_,_,run⟩ := returned run
  exact ok.emit run valid

theorem scope {body place} (ok : Safe w d p)
    (run : parser.declarations.Parser.scope p body place = .ok q) : Safe w d q := by
  rw [parser.declarations.Parser.scope] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  have state : Safe w d {p with declarations := {p.declarations with tables := v}} :=
    ⟨ok.numbers,ok.tape,ok.entries,ok.frames⟩
  apply state.body _ run
  trivial

theorem delimited {what} (ok : Safe w d p)
    (run : Parser.delimited p what = .ok q)
    (valid : DelimitedName w.text what) : Safe w d q := by
  rw [Parser.delimited] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨entry,_⟩,start,run⟩ := returned run
  have moved := ok.input ((ok.tape.advance take).2.begin start)
  cases entry
  · cases Result.ok_injective run;exact moved
  obtain ⟨block,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨⟨i,_⟩,body,run⟩ := returned run
  obtain ⟨mid,small⟩ := ok.entries.bundle alloc
  obtain ⟨_,plan,run⟩ := returned run
  have scheduled := (moved.arena (mid.body body small)).expression
    (x := .Body what i p.input.at) valid plan
  cases block
  · rw [parser.declarations.Parser.start_parentheses] at run
    exact scheduled.scope run
  rw [parser.declarations.Parser.start_block] at run
  exact scheduled.scope run

theorem arguments {supply} (ok : Safe w d p) (valid : SupplyName w.text supply)
    (run : Parser.arguments p supply = .ok q) : Safe w d q := by
  rw [Parser.arguments] at run
  obtain ⟨b,_,run⟩ := returned run
  cases b <;> exact ok.delimited run valid

theorem brackets {lhs} (ok : Safe w d p)
    (run : Parser.brackets p lhs = .ok q) : Safe w d q := by
  rw [Parser.brackets] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨⟨entry,_⟩,start,run⟩ := returned run
  have moved := ok.input ((ok.tape.advance take).2.begin start)
  cases entry
  · cases Result.ok_injective run;exact moved
  obtain ⟨⟨i,_⟩,alloc,run⟩ := returned run
  obtain ⟨entries,small⟩ := ok.entries.bundle alloc
  obtain ⟨_,plan,run⟩ := returned run
  have scheduled := (moved.arena entries).expression
    (x := .Brackets lhs i p.input.at) small plan
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · exact scheduled.expression (x := .List i .Many) small run
  cases Result.ok_injective run;exact scheduled

theorem prefix_not (ok : Safe w d p)
    (run : Parser.prefix_not p = .ok q) : Safe w d q := by
  rw [Parser.prefix_not] at run
  obtain ⟨⟨_,_⟩,take,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  have scheduled := (ok.input (ok.tape.advance take).2).expression
    (x := .Negate p.input.at) trivial plan
  exact scheduled.expression (x := .Expression 4#usize) trivial run

end RustM4.ParserRoom.Safe
