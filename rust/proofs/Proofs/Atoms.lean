import Proofs.Stops
import Proofs.Introducer

/-! Construction of atomic expressions. An identifier and its spelling
have the same extent on entry. String recovery is carried with the
value. All constructors demand a token of the corresponding kind. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader expression grammar Layout Recovery RustM2

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

theorem canStart (k : Kind) (ok : starts k = true) :
    layout.closer k = .ok false ∧ k ≠ .EndOfFile := by
  cases k <;> simp [starts] at ok <;> exact ⟨rfl,by simp⟩

theorem untouched (h : Aligned p m.input.tape) (start : starts (p.word m.input.at.val).kind = true)
    (quiet : Reader.declares m.input = .ok false) :
    Parser.recover_operand m = .ok (false,m) := by
  obtain ⟨plain,nonempty⟩ := canStart _ start
  simp [Parser.recover_operand,current h,Reader.prev,h.previous,plain,sameKind,nonempty,
    startsAt,start,quiet]

inductive Atomic (t : Token) : raw.Form → Prop where
  | yes : t.kind = .KeywordTrue → Atomic t (.Boolean true)
  | no : t.kind = .KeywordFalse → Atomic t (.Boolean false)
  | number (n : lexer.NumberId) : t.kind = .Number → t.payload = .Number n → Atomic t (.Number n)
  | text (s : Span) : t.kind = .StringLiteral → t.payload = .Content s → Atomic t (.Text s t.fault.isSome)

def yieldAt (m : Parser) (f : raw.Form) (s : Span) (depth : Usize)
    (size : m.tree.nodes.val.length < Usize.max) : Parser :=
  {m with
    result := some (Arena.fresh m.tree.nodes)
    tree := {m.tree with nodes := Arena.snoc m.tree.nodes ⟨f,some s,some s,depth⟩ size}}

theorem yieldNode (m : Parser) (f : raw.Form) (s : Span) (depth : Usize)
    (size : m.tree.nodes.val.length < Usize.max) :
    Parser.yield_node m f s depth = .ok (yieldAt m f s depth size) := by
  simp [Parser.yield_node,Arena.emit _ _ _ _ size,yieldAt]

def take (m : Parser) (t : Token) := {m with input := consumed m.input t}

def leaf (m : Parser) (t : Token) (f : raw.Form)
    (size : m.tree.nodes.val.length < Usize.max) :=
  yieldAt (take m t) f t.span 0#usize size

theorem atomic (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (quiet : Reader.declares m.input = .ok false) {f : raw.Form}
    (atom : Atomic (p.word m.input.at.val) f) (size : m.tree.nodes.val.length < Usize.max) :
    Steps text m (.Expr .Primary::xs) (leaf m (p.word m.input.at.val) f size) xs := by
  have starts' : starts (p.word m.input.at.val).kind = true := by
    cases atom <;> simp_all [starts]
  apply Steps.keep live
  intro s _
  have ok := untouched (m := {m with stack := s}) h starts' quiet
  cases atom with
  | yes y | no y =>
    simp [dispatch,Parser.parse_expression,Parser.primary,need h,ok,current h,y,sameKind,
      move _ _ (current h),Parser.yield_node,Arena.emit _ _ _ _ size,leaf,take,yieldAt]
  | number _ k u | text _ k u =>
    simp [dispatch,Parser.parse_expression,Parser.primary,need h,ok,current h,k,u,text_form,
      core.option.Option.is_some,move _ _ (current h),Parser.yield_node,
      Arena.emit _ _ _ _ size,leaf,take,yieldAt]

theorem noGrace (h : Aligned p m.input.tape) (word : Token)
    (next : (p.word m.input.at.val).kind ≠ .Tilde) :
    Parser.tildes m word = .ok (⟨word,0#usize,true⟩,m) := by
  unfold Parser.tildes
  rw [Parser.tildes_loop]
  simp [check h,next]

theorem identifier (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (quiet : Reader.declares m.input = .ok false)
    (word : (p.word m.input.at.val).kind = .Identifier)
    (next : (p.word (m.input.at.val+1)).kind ≠ .Tilde)
    (size : m.tree.nodes.val.length < Usize.max) :
    let t := p.word m.input.at.val
    Steps text m (.Expr .Primary::xs) (leaf m t (.Resolve t.span) size) xs := by
  apply Steps.keep live
  intro s _
  have starts' : starts (p.word m.input.at.val).kind = true := by simp [word,starts]
  have ok := untouched (m := {m with stack := s}) h starts' quiet
  let t := p.word m.input.at.val
  have lt : m.input.at.val < m.input.tape.end.val := by
    rw [h.last,←not_le,←p.final];simp [word]
  have tail : (p.word (consumed m.input t).at.val).kind ≠ .Tilde := by
    simpa [t,consumed,word,h.next m.input.at lt] using next
  have suffix := noGrace (m := {m with input := consumed m.input t,stack := s}) h t tail
  dsimp only [t] at suffix
  simp [dispatch,Parser.parse_expression,Parser.primary,need h,ok,current h,word,
    Parser.name,sameKind,move _ _ (current h),suffix,reader.through,Parser.reference,
    Arena.emit _ _ _ _ size,leaf,take,yieldAt]

end RustM3.Machine
