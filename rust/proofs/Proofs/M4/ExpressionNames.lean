import Proofs.M4.ExpressionStart

/-! A detached Grace marker changes reporting, never the spelling
written into the inner Resolve node. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.grammar

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem result {n} (ok : Safe w d p) : Safe w d {p with result := n} :=
  ⟨ok.numbers,ok.tape,ok.entries,ok.frames⟩

theorem reference {t : lexer.Token} {grace span b n} (ok : Safe w d p)
    (source : Words.Within w.text t.span)
    (run : Parser.reference p t grace span b = .ok (n,q)) : Safe w d q := by
  rw [Parser.reference] at run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  have mid := ok.arena (ok.entries.emit make source)
  cases b
  · obtain ⟨_,err,run⟩ := returned run
    cases Result.ok_injective run
    exact mid.input (ok.tape.error err)
  by_cases hp : (grace.prefix != 0#usize) = true
  · simp only [hp,↓reduceIte] at run
    obtain ⟨⟨_,_⟩,wrap,run⟩ := returned run
    cases Result.ok_injective run
    exact mid.arena (mid.entries.emit wrap trivial)
  by_cases hs : (grace.suffix != 0#usize) = true
  · simp only [hp,hs,↓reduceIte] at run
    obtain ⟨⟨_,_⟩,wrap,run⟩ := returned run
    cases Result.ok_injective run
    exact mid.arena (mid.entries.emit wrap trivial)
  simp only [hp,hs,↓reduceIte] at run
  cases Result.ok_injective run
  exact mid

private abbrev Tildes (w : Driver.SourceFile) (d : raw.Document) (p : parser.Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      parser.declarations.Declarations × parser.Stack × Option raw.Node × Run) =>
    Safe w d p → Safe w d ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1⟩)

private theorem tildes_loop :
    ∀ p x, Tildes w d p (Parser.tildes_loop p x) := by
  apply Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes w d p (loop p x))
  · frame_admissible
  intro loop ih p x out run ok
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact ok
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact ok
  obtain ⟨⟨_,r⟩,take,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run (ok.input (ok.tape.advance take).2)

theorem tildes {first x} (ok : Safe w d p)
    (run : Parser.tildes p first = .ok (x,q)) : Safe w d q := by
  rw [Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact tildes_loop _ _ _ loop ok

theorem identifier_expr (ok : Safe w d p)
    (run : Parser.name p = .ok q) : Safe w d q := by
  rw [Parser.name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨hasPrefix,_,run⟩ := returned run
  cases hasPrefix
  · obtain ⟨⟨_,_⟩,move,run⟩ := returned run
    obtain ⟨tok,tape⟩ := ok.tape.advance move
    obtain ⟨⟨_,_⟩,suf,run⟩ := returned run
    have mid := (ok.input tape).tildes suf
    obtain ⟨s,attach,run⟩ := returned run
    have state : Safe w d s := by
      split at attach
      · cases Result.ok_injective attach;exact mid
      obtain ⟨_,own,attach⟩ := returned attach
      cases Result.ok_injective attach
      exact mid.input (mid.tape.own own)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    exact (state.reference tok.source make).result
  obtain ⟨⟨_,_⟩,move,run⟩ := returned run
  obtain ⟨⟨_,_⟩,pre,run⟩ := returned run
  have mid := (ok.input (ok.tape.advance move).2).tildes pre
  obtain ⟨id,_,run⟩ := returned run
  cases id
  case' true =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case true =>
      obtain ⟨attached,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨tok,tape⟩ := mid.tape.advance take
      obtain ⟨⟨_,_⟩,suf,run⟩ := returned run
      have read := (mid.input tape).tildes suf
      obtain ⟨s,attach,run⟩ := returned run
      have state : Safe w d s := by
        split at attach
        · cases Result.ok_injective attach;exact read
        obtain ⟨_,own,attach⟩ := returned attach
        cases Result.ok_injective attach
        exact read.input (read.tape.own own)
      obtain ⟨_,_,run⟩ := returned run
      cases attached
      all_goals
        obtain ⟨⟨_,_⟩,make,run⟩ := returned run
        cases Result.ok_injective run
        exact (state.reference tok.source make).result
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,err,run⟩ := returned run
    obtain ⟨_,own,run⟩ := returned run
    exact (mid.input ((mid.tape.error err).own own)).placeholder run

end RustM4.ParserRoom.Safe
