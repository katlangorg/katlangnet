import Proofs.Driver.Simulation

/-! The four literal constructors use their original token and retain rejected-string provenance. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

open Machine

variable {m q : Parser} {e : Term} {loc : source.Span}

/-- A primitive may produce a placeholder without consuming a word
when it hands an operand boundary back to the caller. -/
theorem atomResult {f : raw.Form} {g : Syntax.Form} (trip : Trip w r m p q a)
    (movement : Productive w p a) (cost : bill q a ≤ bill m p + 10)
    (form : Saved r q.tree (.form f) (.form g)) (small : bulk (beneath g) ≤ 1)
    (space : q.tree.nodes.val.length < Usize.max) (loc : source.Span) :
    Finished w r m p 30 370 (yieldAt q f loc 0#usize space) a (located g loc) := by
  refine ⟨⟨trip.emitted _ _ _ _,form.emit loc 0#usize space,?_⟩,movement⟩
  unfold Paid
  rw [postedCost,located,termAmount]
  unfold bonus
  split <;> omega

theorem bill_word (m : Parser) (p : Point) (t : Token) :
    bill (Machine.take m t) (p.advance t) = bill m p := rfl

theorem literalResult {f : raw.Form} (live : Live w r p m)
    (atom : Machine.Atomic (w.s.word p.index) f)
    (space : m.tree.nodes.val.length < Usize.max) :
    ∃ e, Read w (literal w.s (w.s.word p.index)) p (advancePoint w p) e ∧
      Finished w r m p 30 370 (Machine.leaf m (w.s.word p.index) f space) (advancePoint w p) e := by
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by
    cases atom <;> simp_all
  have moved := fromWord live ne
  have progress : Productive w p (advancePoint w p) :=
    fun _ => by rw [progression ne]; omega
  have cost : bill (Machine.take m (w.s.word p.index)) (advancePoint w p) ≤ bill m p + 10 :=
    Nat.le_add_right _ _
  cases atom with
  | yes k =>
    refine ⟨_,?_,atomResult moved progress cost (fun _ _ => .boolean (b := true))
      (by simp [beneath,bulk_nil]) space _⟩
    unfold literal
    rw [k]
    exact .view (.pass (.value _ _))
  | no k =>
    refine ⟨_,?_,atomResult moved progress cost (fun _ _ => .boolean (b := false))
      (by simp [beneath,bulk_nil]) space _⟩
    unfold literal
    rw [k]
    exact .view (.pass (.value _ _))
  | number i k token =>
    refine ⟨_,?_,atomResult moved progress cost (fun _ _ => .num (i := i))
      (by simp [beneath,bulk_nil]) space _⟩
    unfold literal
    rw [k,token]
    exact .view (.pass (.value _ _))
  | text s k token =>
    refine ⟨_,?_,atomResult moved progress cost (fun _ _ => .string (s := s))
      (by simp [beneath,bulk_nil]) space _⟩
    unfold literal
    rw [k,token]
    exact .view (.pass (.value _ _))

end

/-! Operand recovery either returns without changes or produces one result. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {m : Parser}

abbrev Attempt := Parser → Result (Bool × Parser)

inductive Probe (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (test : Attempt) (act : Judgement (Option Term)) : Prop where
  | untouched : (∀ s, test {m with stack := s} = .ok (false,{m with stack := s})) →
    Read w act p p none → Probe w r m p test act
  | inserted {q' : Parser} {a' : Point} {e' : Term} : (∀ s, test {m with stack := s} = .ok (true,{q' with stack := s})) →
    Read w act p a' (some e') → Finished w r m p 30 370 q' a' e' → Probe w r m p test act

variable {test other : Attempt} {act sub : Judgement (Option Term)}

theorem Probe.before (h : Probe w r m p test act)
    (same : ∀ s, other {m with stack := s} = test {m with stack := s})
    (derive : ∀ a x, Read w act p a x → Read w sub p a x) :
    Probe w r m p other sub := by
  cases h with
  | untouched step read => exact .untouched (fun s => (same s).trans (step s)) (derive _ _ read)
  | inserted step read fact => exact .inserted (fun s => (same s).trans (step s)) (derive _ _ read) fact

theorem placeholder (live : Live w r p m)
    (h : At w r m.tree a v) (next : Ends p a) (adv : Productive w p a)
    (room : m.tree.nodes.val.length < Usize.max) (loc : source.Span) :
    Finished w r m p 30 370 (yieldAt {m with input := v} .Placeholder loc 0#usize room) a (hole loc) := by
  have trip := Trip.fromReader live h next
  apply atomResult trip adv _ (fun _ _ => .placeholder) (by simp [beneath,bulk_nil])
  simp only [bill,next.holes,next.assignments]
  have := next.cost
  omega

theorem Probe.usingBad {bad : Token} {l : Option Line}
    (live : Live w r p m) (room : m.tree.nodes.val.length < Usize.max)
    (eq : replacement w p l = some bad)
    (hit : ∀ s, test {m with stack := s} =
      .ok (true,yieldAt {m with stack := s,input := Recovery.fillIn m.input (some bad)}
        .Placeholder bad.span 0#usize room))
    (read : Read w act p (filled p (some bad)) (some (hole bad.span))) :
    Probe w r m p test act := by
  have progress := mark_strict eq
  have ok := (live.fill l).2
  rw [eq] at ok
  have next : Ends p (filled p (some bad)) :=
    ⟨le_rfl,progress.le,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩
  apply Probe.inserted _ read (placeholder live ok next _ room _)
  · exact hit
  · intro _
    simp [positionOf,filled]
    exact progress

end

/-! Restore the short-circuit sharing of the extracted operand checks. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser}

/-- Factor the shared continuation of the extracted short-circuit
branches. These are equations on the generated function, independent
of a derivation or a correctness hypothesis. -/
def claimOperand (m : Parser) (prev : Token) : Result (Bool × Parser) := do
  let d ← Reader.declares m.input
  if d then
    let (o,z) ← Reader.stand_in m.input none
    match o with
    | none =>
      let v ← Reader.own z
      let same ← Reader.same_line v
      let a ← Reader.error v (.MissingOperand prev.kind same) prev.span
      let n ← Parser.after_token {m with input := a} prev
      .ok (true,n)
    | some bad =>
      let n ← Parser.placeholder {m with input := z} bad.span
      .ok (true,n)
  else .ok (false,m)

def atBound (m : Parser) (prev : Token) (last : Bool) : Result (Bool × Parser) := do
  let star ← Token.is prev .Star
  if star then
    if last then
      let a ← Reader.error m.input .MissingProduct prev.span
      let n ← Parser.after_token {m with input := a} prev
      .ok (true,n)
    else claimOperand m prev
  else claimOperand m prev

def tryLine (m : Parser) (prev t : Token) (last : Bool) : Result (Bool × Parser) := do
  let bad ← Token.is prev .Bad
  let line ← if bad then Result.ok (some t.line) else .ok none
  let (o,z) ← Reader.stand_in m.input line
  match o with
  | none => atBound {m with input := z} prev last
  | some x =>
    let n ← Parser.placeholder {m with input := z} x.span
    .ok (true,n)

set_option maxHeartbeats 2000000 in
theorem recoverAt (t prev : Token) (c : Bool)
    (cur : Reader.current m.input = .ok t)
    (prior : Reader.prev m.input = .ok prev)
    (follow : Reader.continues m.input = .ok c) :
    Parser.recover_operand m = if !Layout.starts t.kind &&
      (terminal t.kind || t.kind == .Comma || t.kind == .Semicolon || c)
      then tryLine m prev t (terminal t.kind) else atBound m prev (terminal t.kind) := by
  simp only [Parser.recover_operand,cur,prior,bind_ok,closerAt,Layout.sameKind t,
    Layout.startsAt,follow]
  cases t with
  | mk k l u s f x =>
    cases k <;> simp [Layout.starts,terminal] <;> try split <;> simp_all only [Bool.not_eq_true]
    all_goals simp [Layout.sameKind,tryLine,atBound,claimOperand]; rfl'

theorem recoverStep (h : Cursor w p m.input) :
    let i := p.index
    let t := w.s.word i
    let prev := w.s.previous i
    Parser.recover_operand m = if mayFill w.s i then tryLine m prev t (terminal t.kind)
      else atBound m prev (terminal t.kind) :=
  recoverAt _ _ _ h.current h.previous h.follows

end

/-! A product at a boundary and a declaration protected from an incomplete expression. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {p : Point} {z : Reader}

variable {m y : Parser} {xs : List Action}

theorem boundary (h : Live w r p m)
    (budget : Allows w m p xs 30) :
    Probe w r m p (fun y => atBound y (w.s.previous p.index) (terminal (w.s.word p.index).kind))
      (atBoundary w.s p.index) := by
  have room := budget.nodes (by decide)
  have space : Space w p := budget.space (by decide)
  have skip : ∀ s, atBound {m with stack := s} (w.s.previous p.index)
      (terminal (w.s.word p.index).kind) =
    if (w.s.previous p.index).kind = .Star ∧ terminal (w.s.word p.index).kind then
      (do
        let z ← Reader.error m.input .MissingProduct (w.s.previous p.index).span
        let n ← Parser.after_token {m with stack := s,input := z} (w.s.previous p.index)
        .ok (true,n))
    else claimOperand {m with stack := s} (w.s.previous p.index) := by
    intro s
    simp [atBound,Layout.sameKind];split_ifs <;> grind
  unfold atBoundary
  by_cases prod : (w.s.previous p.index).kind = .Star ∧ terminal (w.s.word p.index).kind
  · rw [ite_eq_left prod]
    obtain ⟨n,get,ok⟩ := h.issue space .MissingProduct (w.s.previous p.index).span
    have adv : Productive w p (said p (Grammar.report .MissingProduct (w.s.previous p.index).span)) :=
      fun free => by rw [free.1] at prod; simp at prod
    refine Probe.inserted ?_ (.view (.pass (.value _ _)))
      (placeholder h ok (Ends.err _ _) adv room (after (w.s.previous p.index)))
    intro s
    rw [skip,ite_eq_left prod]
    simp [get,Parser.after_token,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt,Grammar.after]
  rw [ite_eq_right prod]
  cases d : Layout.declares (w.s.label p.index) with
  | false =>
    refine .untouched ?_ (.value _ _)
    intro s
    rw [skip,ite_eq_right prod]
    simp [claimOperand,h.declares,d]
  | true =>
    have read := substitute w p none
    have step := (h.fill none).1
    cases sub : replacement w p none with
    | some bad =>
      rw [sub] at read step
      refine Probe.usingBad h room sub ?_ (thenDo read (.value _ _))
      intro s
      rw [skip,ite_eq_right prod]
      simp [claimOperand,h.declares,d,step,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]
    | none =>
      rw [sub] at read step
      obtain ⟨put,atClaim⟩ := h.own
      obtain ⟨n,get,ok⟩ := atClaim.issue space
        (.MissingOperand (w.s.previous p.index).kind (w.s.same p.index)) (w.s.previous p.index).span
      have adv : Productive w p (said (ownedBy w p) (Grammar.report
          (.MissingOperand (w.s.previous p.index).kind (w.s.same p.index)) (w.s.previous p.index).span)) :=
        fun free => by rw [free.2] at d; contradiction
      refine Probe.inserted ?_ (thenDo read (.view (.pass (.view (.pass (.value _ _))))))
        (placeholder h ok ⟨le_rfl,le_rfl,by simp [said,ownedBy],by simp [said,ownedBy],rfl,rfl,rfl,rfl⟩ adv room (after (w.s.previous p.index)))
      intro s
      rw [skip,ite_eq_right prod]
      have line : Reader.same_line (claimOn w p m.input) = .ok (w.s.same p.index) := atClaim.line
      simp [claimOperand,h.declares,d,step,Recovery.fillIn,put,line,get,Parser.after_token,
        Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt,Grammar.after]

end

/-! Grammar reduction for a missing operand and the branch that hands control to a primary. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {p : Point}

variable {m : Parser} {xs : List Action}

theorem probe (h : Live w r p m)
    (budget : Allows w m p xs 30) :
    Probe w r m p Parser.recover_operand (missing w.s p.index) := by
  have rest := boundary h budget
  have eq (s : Stack) := recoverStep (m := {m with stack := s}) h.toCursor
  unfold missing
  cases allow : mayFill w.s p.index with
  | false =>
    apply rest.before _ (fun _ _ g => g)
    intro s
    rw [eq,allow];rfl
  | true =>
    have read := substitute w p (fillLine w.s p.index)
    have step := (h.fill (fillLine w.s p.index)).1
    have line : (if (w.s.previous p.index).kind = .Bad then Result.ok (some (w.s.word p.index).line)
        else .ok none) = .ok (fillLine w.s p.index) := by unfold fillLine;split <;> rfl
    cases sub : replacement w p (fillLine w.s p.index) with
    | none =>
      rw [sub] at read step
      apply rest.before _ (fun _ _ g => thenDo read g)
      intro s
      rw [eq,allow]
      simp [tryLine,Layout.sameKind,line,step,Recovery.fillIn]
    | some bad =>
      rw [sub] at read step
      have room := budget.nodes (by decide)
      refine Probe.usingBad h room sub ?_ (thenDo read (.value _ _))
      intro s
      rw [eq,allow]
      simp [tryLine,Layout.sameKind,line,step,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]

def Passing (w : SourceFile) (m : Parser) (p : Point) :=
  mayRecover w.s p.index = true →
    ∀ s, Parser.recover_operand {m with stack := s} = .ok (false,{m with stack := s})

abbrev AtomRun (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action) :=
  Runs w m p (.Expr .Primary :: xs) (atom w.s) xs (Finished w r m p 30 370)

theorem consider (h : Live w r p m) (budget : Allows w m p xs 30)
    (go : Passing w m p →
      Runs w m p (.Expr .Primary :: xs) (primaryTerm w.s p.index) xs (Finished w r m p 30 370)) :
    AtomRun w r m p xs := by
  unfold AtomRun atom
  apply Runs.inspect
  dsimp only [join]
  cases may : mayRecover w.s p.index with
  | false => exact go (by intro yes;rw [may] at yes; contradiction)
  | true =>
    cases probe h budget with
    | untouched step read => exact follows read (go (fun _ => step))
    | inserted step read fact =>
      refine .done (Steps.keep h.live ?_) (thenDo read (.value _ _)) fact
      intro s _
      simp [dispatch,Parser.parse_expression,Parser.primary,h.recover,may,step]

end

end RustM3.Driver
