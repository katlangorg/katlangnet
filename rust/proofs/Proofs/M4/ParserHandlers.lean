import Proofs.M4.ParserStack
import Proofs.M4.ParserContainers

/-! The three parser dispatches and the depth exit consume a popped
frame. The type of its saved offsets matters when a delimiter closes.
These are invariants over the unmodified M3 parser. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 parser

structure Safe (w : Driver.SourceFile) (d : raw.Document) (p : Parser) : Prop where
  numbers : d.numbers = w.initial.numbers
  tape : SameTape w p.input
  entries : Entries w.text d p.tree
  frames : ReadyStack w.text p.stack

variable {w : Driver.SourceFile} {d : raw.Document} {p q : Parser}

structure Handlers (w : Driver.SourceFile) (d : raw.Document) : Prop where
  expr : ∀ {p q x}, Safe w d p → ExpressionSlots w.text x →
    expression.Parser.parse_expression p x = .ok q → Safe w d q
  pattern : ∀ {p q x}, Safe w d p → ActionSlots w.text (.Pattern x) →
    patterns.Parser.parse_pattern p w.text x = .ok q → Safe w d q
  body : ∀ {p q x}, Safe w d p → BodySlots x →
    declarations.Parser.parse_body p w.text x = .ok q → Safe w d q

theorem Handlers.reached (all : Handlers w d) (numbers : d.numbers = w.initial.numbers)
    (path : Reached w p) : Safe w d p := by
  induction path with
  | start => exact ⟨numbers,rfl,Entries.start w _,ReadyStack.start w⟩
  | @next m a s q _ _ pop step ih =>
    obtain ⟨typed,rest⟩ := ih.frames.pop pop
    have old : Safe w d {m with stack := s} := ⟨numbers,ih.tape,ih.entries,rest⟩
    cases a with
    | Expr => exact all.expr old typed step
    | Body => exact all.body old typed step
    | Pattern => exact all.pattern old typed step
    | Exit =>
      cases Result.ok_injective step
      exact ⟨numbers,ih.tape,ih.entries,rest⟩

theorem partial_tables {t cap profile} (read : parser.parse t cap profile = .ok d)
    (le : t.val.length ≤ 2097152) (all : ∀ w, Handlers w d) : Entries t d d.tree := by
  obtain ⟨w,rfl,_,_,numbers,p,seen,_,tree⟩ := actual le read
  rw [←tree]
  exact ((all w).reached numbers seen).entries

theorem Safe.expression {x} (ok : Safe w d p) (safe : ExpressionSlots w.text x)
    (run : Parser.expression p x = .ok q) : Safe w d q := by
  rw [Parser.expression] at run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨ok.numbers,ok.tape,ok.entries,ok.frames.push push safe⟩

theorem Safe.body {x} (ok : Safe w d p) (safe : BodySlots x)
    (run : Parser.body p x = .ok q) : Safe w d q := by
  rw [Parser.body] at run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨ok.numbers,ok.tape,ok.entries,ok.frames.push push safe⟩

theorem Safe.number_index {x i} (ok : Safe w d p) (token : OnTape w x)
    (kind : x.kind = .Number) (payload : x.payload = .Number i) : numeral d i := by
  unfold numeral
  rw [ok.numbers]
  exact token.number kind i payload

end RustM4.ParserRoom
