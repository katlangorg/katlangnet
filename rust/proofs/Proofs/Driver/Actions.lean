import Proofs.Driver.MissingOperands

/-! Bind a particular handler to a real frame and recover the owner of any closer. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

variable {m q : Parser} {xs ys : List Action} {e : Term}

abbrev Handler := Parser → Result Parser

def Applies (w : SourceFile) (m : Parser) (frame : Action) (handler : Handler) :=
  ∀ s, dispatch w.text {m with stack := s} frame = handler {m with stack := s}

variable {frame : Action} {handler next : Handler}

theorem Applies.keep (h : Applies w m frame handler) (live : m.input.stopped = false)
    (step : ∀ s, handler {m with stack := s} = .ok {q with stack := s}) :
    Steps w.text m (frame::xs) q xs :=
  Steps.keep live (fun s _ => (h s).trans (step s))

theorem Applies.step (h : Applies w m frame handler) (live : m.input.stopped = false)
    (advance : ∀ s, Pending s xs → ∃ t, Pending t ys ∧
      handler {m with stack := s} = .ok {q with stack := t}) :
    Steps w.text m (frame::xs) q ys := by
  apply Steps.single live
  intro s before
  obtain ⟨t,after,ok⟩ := advance s before
  exact ⟨t,after,(h s).trans ok⟩

theorem Applies.change (h : Applies w m frame handler)
    (eq : ∀ s, handler {m with stack := s} = next {m with stack := s}) :
    Applies w m frame next := fun s => (h s).trans (eq s)

abbrev RunTerm (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action)
    (frame : Action) (act : Judgement Term) :=
  Runs w m p (frame :: xs) act xs (Finished w r m p 30 370)

theorem Cursor.owes (h : Cursor w p v) (k : Kind) :
    recovery.Owed.owns v.owed k = .ok (decide (k ∈ p.expected)) := by
  obtain ⟨cs,ok,eq⟩ := h.opens
  rw [Recovery.owner ok,eq]

theorem Cursor.inside (h : Cursor w p v) :
    recovery.Owed.inside v.owed = .ok (decide (p.expected ≠ [])) := by
  obtain ⟨cs,ok,eq⟩ := h.opens
  rw [←eq]
  simp [recovery.Owed.inside,eqval,ok.paren,ok.bracket]
  cases cs with
  | nil => simp [eqval,ok.brace]
  | cons c cs =>
    cases c <;> simp [Recovery.expected]; simp [ok.brace,Recovery.expected]

theorem Cursor.ownsEnd (h : Cursor w p v) {k : Kind} (mem : k ∈ p.expected) :
    terminal k = true := by
  obtain ⟨cs,_,eq⟩ := h.opens
  rw [←eq] at mem
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  cases e <;> rfl

end

/-! Distinguish a reported primary from a closer that must be returned to its enclosing construct. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {z : Reader}

variable {m y : Parser} {xs : List Action}

theorem movedAfter (w : SourceFile) {msg : Message}
    (k : (w.s.word p.index).kind ≠ .EndOfFile) :
    Productive w p (ownedBy w (advancePoint w (said p msg))) := by
  intro _
  have g : positionOf (ownedBy w (advancePoint w (said p msg))) = positionOf (advancePoint w p) := rfl
  rw [g,progression k];omega

theorem junk {frame : Action} (h : Live w r p m)
    (budget : Allows w m p xs 30)
    (k : (w.s.word p.index).kind ≠ .EndOfFile)
    (what : Problem) (plain : Plain what)
    (usual : reserved (Grammar.report what (w.s.word p.index).span plain) = false)
    (go : Applies w m frame (fun z => Parser.junk z (w.s.word p.index) what)) :
    RunTerm w r m p xs frame (misplaced w.s (w.s.word p.index) what plain) := by
  have room := budget.nodes (by decide)
  obtain ⟨n,get,ok⟩ := h.issue (budget.space (by decide)) what _ plain usual
  obtain ⟨skip,after⟩ := ok.skip k
  refine .done (go.keep h.live ?_) (.view (.pass (.view (.pass (.view (.pass (.value _ _)))))))
    (placeholder h after (Ends.ignore w p _) (movedAfter w k) room _)
  intro s
  simp [Parser.junk,get,skip,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]

theorem close_eq (k : Kind) : layout.closer k = .ok (terminal k && decide (k ≠ .EndOfFile)) := by
  cases k <;> rfl

abbrev blamed (p : Point) (k : Kind) :=
  k = .EndOfFile ∨ terminal k = false ∨ k ∈ p.expected ∨ p.expected = []

theorem unexpectedStep (h : Cursor w p m.input) (t : Token) :
    Parser.unexpected m t =
      (do
        let y ← if blamed p t.kind then do
            let z ← Reader.error m.input (.Unexpected t.kind) t.span
            if t.kind ∈ p.expected ∨ t.kind = .EndOfFile then .ok z
            else Reader.skip z
          else .ok m.input
        Parser.placeholder {m with input := y} t.span) := by
  by_cases owes : t.kind ∈ p.expected <;> by_cases end' : t.kind = .EndOfFile <;>
    simp [Parser.unexpected,h.owes,close_eq,h.inside,Layout.sameKind,blamed,owes,end']
  split_ifs <;> first | rfl' | grind

end

/-! A held closer has an owner. An unowned one either belongs to an active boundary or is consumed as a root error. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {p : Point} {z : Reader}

variable {m : Parser} {xs : List Action}

theorem unexpectedCase {frame : Action} (h : Live w r p m)
    (budget : Allows w m p xs 30)
    (go : Applies w m frame (fun z => Parser.unexpected z (w.s.word p.index))) :
    RunTerm w r m p xs frame (unexpected w.s (w.s.word p.index)) := by
  have room := budget.nodes (by decide)
  have reduce (s : Stack) := unexpectedStep (m := {m with stack := s}) h.toCursor (w.s.word p.index)
  unfold RunTerm unexpected
  apply Runs.inspect
  dsimp only [join]
  simp only [List.contains_iff_mem]
  by_cases loud : blamed p (w.s.word p.index).kind
  · rw [ite_eq_left loud]
    obtain ⟨n,get,ok⟩ := h.issue (budget.space (by decide))
      (.Unexpected (w.s.word p.index).kind) (w.s.word p.index).span
    apply Runs.inspect
    apply Runs.pass
    dsimp only [join]
    by_cases keep : (w.s.word p.index).kind ∈ p.expected ∨ (w.s.word p.index).kind = .EndOfFile
    · have stay : terminal (w.s.word p.index).kind = true := by
        rcases keep with promised|eof
        · exact h.ownsEnd promised
        rw [eof];rfl
      have adv : Productive w p (said p (Grammar.report
          (.Unexpected (w.s.word p.index).kind) (w.s.word p.index).span)) :=
        fun free => by rw [free.1] at stay;contradiction
      simp only [Bool.and_eq_true,bne_iff_ne]
      rw [ite_eq_right (by grind)]
      refine .done (go.keep h.live ?_) (.value _ _) (placeholder h ok (Ends.err _ _) adv room _)
      intro s
      rw [reduce]
      simp [loud,keep,get,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]
    obtain ⟨drop,final⟩ := ok.skip (show (w.s.word p.index).kind ≠ .EndOfFile from
      fun eq => keep (.inr eq))
    simp only [Bool.and_eq_true,bne_iff_ne]
    rw [ite_eq_left (by grind)]
    refine .done (go.keep h.live ?_) (.view (.pass (.view (.pass (.value _ _)))))
      (placeholder h final (Ends.ignore w p _) (movedAfter w (fun eq => keep (.inr eq))) room _)
    intro s
    rw [reduce]
    simp [loud,keep,get,drop,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]
  rw [ite_eq_right loud]
  have adv : Productive w p p := fun free => (loud (.inr (.inl free.1))).elim
  refine .done (go.keep h.live ?_) (.value _ _) (placeholder h h.toAt (Ends.refl _) adv room _)
  intro s
  rw [reduce]
  simp [loud,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]

end

/-! Contracts for mutually dependent expression forms, indexed by source progress. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {m q : Parser} {xs : List Action} {e : Term}

/-- A nonterminal may invoke its children once its progress coordinate
reaches i. Equal coordinates are used only along the finite hierarchy
of grammar forms. -/
def ParseTerm (w : SourceFile) (i : Nat) (key : Category Term)
    (action : Step) (fee fed : Nat) :=
  ∀ ⦃r p m xs⦄, i ≤ positionOf p → Live w r p m → Allows w m p xs fee →
    Runs w m p (.Expr action :: xs) (part key) xs (Finished w r m p fee fed)

def Atoms (w : SourceFile) (i : Nat) := ParseTerm w i .atom .Primary 30 370

def Unary (w : SourceFile) (i : Nat) := ParseTerm w i .unary .Unary 52 350

def Expressions (w : SourceFile) (i : Nat) := ∀ (k : Usize),
  ParseTerm w i (.expression k.val) (.Expression k) 64 336

def ExtendTerm (w : SourceFile) (i : Nat) (key : Term → Category Term)
    (action : Step) (fee fed : Nat) :=
  ∀ ⦃r p m xs left⦄, i ≤ positionOf p → Live w r p m → Ready r m left →
    Allows w m p xs (amount left+fee) →
    Runs w m p (.Expr action :: xs) (part (key left)) xs
      (ResultOf w r m p (amount left+fee) fed)

def Postfix (w : SourceFile) (i : Nat) := ExtendTerm w i .postfix .Postfix 12 400

def Operators (w : SourceFile) (i : Nat) := ∀ (k : Usize),
    ExtendTerm w i (.infixTail k.val) (.Operators k) 8 400

theorem toNext {i : Nat} (lo : i ≤ positionOf p) (strict : positionOf p < positionOf a) :
    i+1 ≤ positionOf a := by omega

theorem steady {fee fed : Nat} (live : Live w r p m) (ready : Ready r m e) :
    ResultOf w r m p (amount e+fee) fed m p e :=
  ⟨Trip.refl live,ready,Paid.same _ _ (by simp [bonus])⟩

theorem billInput (v : Reader) :
    bill {m with input := v} p = bill m p := rfl
theorem billError (m : Parser) (p : Point) (msg : Message) :
    bill m (said p msg) = bill m p+1 := by simp [bill,said,Nat.add_assoc]

theorem Trip.incurs {fee result : Nat} (h : Trip w r m p q a)
    (strict : positionOf p < positionOf a) (cost : bill q a + result ≤ bill m p + 768 + fee) :
    Paid m p q a fee result := by
  have := h.forward
  unfold Paid;omega

end

end RustM3.Driver
