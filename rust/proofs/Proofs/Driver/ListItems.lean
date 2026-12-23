import Proofs.Driver.SeparatedItems
import Proofs.Driver.OpenSlots
import Proofs.Driver.Bundles
import Proofs.Driver.CallSupply

/-! An implicit separator occurs only between legal starting tokens outside a declaration head. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m : Parser} {xs : List Action}

variable {id : raw.Bundle} {lines : Lines}

theorem canBegin (k : Kind) (ok : Layout.starts k = true) : terminal k = false := by
  cases k <;> first | rfl | contradiction

theorem nextBare (step : MoreStep w m t p id lines) (h : At w r t p m.input)
    (room : xs.length < Usize.max) (space : Space w p) (nc : (w.s.word p.index).kind ≠ .Comma)
    (ns : (w.s.word p.index).kind ≠ .Semicolon) : SlotMove w r m t p id lines xs := by
  obtain ⟨n,last,put⟩ := step.put
  have ready := fun s => MoreStep.last s last
  let tkn := w.s.word p.index
  by_cases more : (w.s.same p.index = true ∨ lines = .Many) ∧
      Layout.starts tkn.kind = true ∧ Layout.declares (w.s.label p.index) = false
  · have yes := more.2.1
    have no := more.2.2
    have valid : available w p := ⟨canBegin _ yes,no⟩
    have begin' : ∀ a,
        Read w (if w.s.same p.index then separate w.s tkn .Unseparated else pure ()) p a () →
        Read w (nextSlot w.s (oneOrMany lines)) p a true := by
      intro a act
      unfold nextSlot;apply Derives.view;dsimp only [join]
      rw [ite_eq_right nc,ite_eq_right ns]
      have cond : ¬((!w.s.same p.index && (oneOrMany lines matches .one)) = true) := by
        rcases more.1 with same|many
        · simp [same]
        rw [many];simp [oneOrMany]
      erw [ite_eq_right cond,ite_eq_right (by simp [←show tkn = w.s.word p.index from rfl,yes,no])]
      cases same : w.s.same p.index <;> rw [same] at act
      · cases act;exact .value _ _
      exact thenDo act (.value _ _)
    cases same : w.s.same p.index with
    | false =>
      obtain rfl : lines = .Many := more.1.resolve_left (by simp [same])
      refine ⟨p,m.input,true,begin' _ ?_,h,.refl _,fun _ => .inr valid,step.again room ?_⟩
      · rw [same];exact .value _ _
      intro s
      simp [Parser.more,ready,put,h.current,Layout.sameKind,nc,ns,h.line,same,Layout.startsAt,h.declares,no,
        show Layout.starts (w.s.word p.index).kind = true from yes]
    | true =>
      obtain ⟨a,z,sep,act,ok,_,ends⟩ := h.separator tkn .Unseparated space
      refine ⟨a,z,true,begin' _ ?_,ok,ends,fun _ => .inr valid,step.again room ?_⟩
      · rw [same];exact act
      intro s
      dsimp only [tkn] at sep yes
      simp [Parser.more,ready,put,h.current,Layout.sameKind,nc,ns,h.line,same,Layout.startsAt,h.declares,no,yes,sep]
  refine ⟨p,m.input,false,?_,h,.refl _,by simp [KeepsGoing],step.done ?_⟩
  · unfold nextSlot;apply Derives.view;dsimp only [join]
    rw [ite_eq_right nc,ite_eq_right ns]
    unfold tkn at more
    cases lines <;> simp [oneOrMany] at more ⊢ <;> split_ifs <;> first | exact .value _ _ | grind
  intro s
  unfold tkn at more
  cases lines <;> simp [Parser.more,ready,put,h.current,Layout.sameKind,nc,ns,h.line,
    Layout.startsAt,h.declares] <;> grind

theorem nextSlotMove (step : MoreStep w m t p id lines) (h : At w r t p m.input)
    (room : xs.length < Usize.max) (space : Space w p) : SlotMove w r m t p id lines xs := by
  by_cases comma : (w.s.word p.index).kind = .Comma
  · exact nextComma step h room comma
  by_cases semi : (w.s.word p.index).kind = .Semicolon
  · exact nextSemicolon step h room space semi
  exact nextBare step h room space comma semi

end

/-! Whole expression lists with recovery and all separator configurations. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

variable {id : raw.Bundle} {lines : Lines} {es : List Term}

set_option maxRecDepth 4096 in
theorem slotCost (got : Finished w r m p 64 336 q a e)
    (end' : Ends a b) (go : KeepsGoing w a b true)
    (price : bill y b ≤ bill q a + 1) :
    Paid m p y b 96 (amount e+290) := by
  have move := slotProgress got end' go
  have order := got.forward
  have next : positionOf a ≤ positionOf b := Nat.add_le_add end'.progress end'.filled
  have previous := got.paid
  unfold Paid bonus at *
  split at previous <;> omega

theorem continued {k : Parser} {c : Point} {rest : List Term}
    (got : Finished w r m p 64 336 q a e)
    (moved : Apart (.items id) q y) (end' : Ends a b)
    (strict : positionOf p < positionOf b)
    (price : Paid m p y b 96 (amount e+290))
    (done : Returned w r y b id (es++[e]) k c rest) :
    Returned w r m p id es k c (e::rest) := by
  have progress := strict.trans_le done.forward
  refine ⟨done.toLive,((got.toBase.apart _).trans moved).trans done.toApart,
    got.progress.trans (end'.progress.trans done.progress),
    got.filled.trans (end'.filled.trans done.filled),
    done.opensBack.trans (end'.opens.trans got.opensBack),
    done.depthBack.trans (end'.level.trans got.depthBack),fun _ => progress,?_,?_⟩
  · simpa only [List.append_assoc,List.singleton_append] using done.written
  apply price.trans done.paid strict.le done.forward
  rw [amounts_cons,bonus,ite_eq_left progress];omega

theorem slotsRule {i : Nat} (rec' : SlotLists w (i+1)) (expr : Expressions w i) :
    SlotLists w i := by
  intro r p m xs id lines es lo h active written budget
  have start := rows (xs := xs) (text := w.text) h.live id lines (budget.slots (by omega))
  have grant : Allows w m p (moreFrame id lines :: xs) 64 := budget.small (by simp;omega)
  apply Runs.earlier _ start
  apply Runs.child
  change Runs _ _ _ _ (Grammar.slots w.s (oneOrMany lines)) _ _
  unfold Grammar.slots
  apply (expr 0#usize lo h grant).seq
  intro q a e got
  obtain ⟨n,last,node⟩ := got.placed.node
  have reserve : Allows w q a xs (amounts es+amount e+4) := by apply got.allow budget;omega
  have room : amounts es < Usize.max := by unfold Allows at reserve;omega
  obtain ⟨t,put,live,apart,done,price⟩ :=
    putItem got.toLive active (written.grow got.toBase.toExtends) room node
  have frame : MoreStep w q t a id lines := ⟨got.live,⟨n,last,put⟩,got.toCursor⟩
  obtain ⟨b,z,more,read,ok,end',go,step⟩ := nextSlotMove (xs := xs) frame live.toAt
    (reserve.slots (k := 1) (by omega)) (reserve.space (by omega))
  let y := {q with tree := t,input := z}
  have result : Live w r b y := live.reading ok end'.holes end'.assignments
  have moved : Apart (.items id) q y := {apart with }
  have cost : bill y b ≤ bill q a+1 := by
    rw [←price]
    have := end'.cost
    simp [bill,y,end'.holes,end'.assignments];omega
  apply follows read
  cases more with
  | false =>
    exact .done step (.value _ _) (finishedSlot got result moved end' cost done)
  | true =>
    have inc := slotProgress got end' go
    have pay := slotCost got end' go cost
    have allow : Allows w y b xs (amounts (es++[e])+96) :=
      budget.after pay inc.le result.limit (by rw [amounts_append,amounts_one];omega)
    apply Runs.earlier _ step
    change Runs _ _ _ _ (do let rest ← part (.slots (oneOrMany lines)); pure (e::rest)) _ _
    apply (rec' (toNext lo inc) result active done allow).seq
    intro k c rest after
    exact .done (Steps.refl _ _ _) (.value _ _) (continued got moved end' inc pay after)

end

/-! Each square pair gets a fresh list of slots. An immediately closed pair has no slots. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs ys : List Action}

structure Gathered (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Bundle)
    (q : Parser) (a : Point) (es : List Term) : Prop extends Trip w r m p q a where
  saved : Saved r q.tree (.bundle id) (.rows es)
  paid : Paid m p q a 98 (amounts es)

def selections (s : Source) : Judgement (List Term) := do
  if (← peek s).kind = .RBracket then pure [] else part (.slots .several)

def bracketFrame (m : Parser) (n : Option raw.Node) :=
  Action.Expr (.Brackets n (Arena.fresh m.tree.bundles) m.input.at)

theorem readBracketItems {i : Nat} {tkn : Token} {u : Reader} {start : Parser} {frame : Action} {lhs : Option raw.Node}
    (slots : SlotLists w i) (lo : i ≤ positionOf p)
    (h : Live w r p {m with input := v}) (budget : Allows w m p ys 102)
    (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys (fun y => Parser.brackets y lhs))
    (move : Reader.advance m.input = .ok (tkn,u))
    (begin' : Reader.begin u .Bracket 1#usize = .ok (true,v)) :
    Runs w start p (frame::xs) (selections w.s) (bracketFrame m lhs :: ys)
      (Gathered w r m p (Arena.fresh m.tree.bundles)) := by
  let id := Arena.fresh m.tree.bundles
  let temp := {m with input := v}
  let body := bracketFrame m lhs
  have room := budget.bundles (by decide)
  let q := extraItems temp room
  obtain ⟨after,base,fresh,empty,price⟩ := openItems h room
  have free : ¬r (.items id) := fun used => fresh (h.ownedSlots _ used)
  have size := budget.slots (k := 2) (by decide)
  unfold selections;apply Runs.inspect
  dsimp only [join]
  by_cases nil : (w.s.word p.index).kind = .RBracket
  · rw [ite_eq_left nil]
    refine .done (entry.step live ?_) (.value _ _)
      ⟨⟨after.close,{base with },le_rfl,le_rfl,rfl,rfl⟩,empty.seal free,?_⟩
    · intro s rest
      obtain ⟨z,put,stack⟩ := Machine.push rest body (by omega)
      refine ⟨z,stack,?_⟩
      simp only [body,bracketFrame] at put
      simp [Parser.brackets,move,begin',Arena.bundle _ room,Parser.expression,put,h.check,nil,
        extraItems]
    simp [Paid,price,totalAmount,billInput]
  rw [ite_eq_right nil]
  have first : Steps w.text start (frame::xs) q (slotFrame id .Many::body::ys) := by
    apply entry.step live
    intro s rest
    obtain ⟨z,put,one⟩ := Machine.push rest body (by omega)
    obtain ⟨t,push,two⟩ := Machine.push one (slotFrame id .Many) (by simp;omega)
    refine ⟨t,two,?_⟩
    simp only [body,bracketFrame,slotFrame,id] at put push
    simp [Parser.brackets,move,begin',Arena.bundle _ room,Parser.expression,put,h.check,nil,push,
      q,temp,extraItems]
  have grant : Allows w q p (body::ys) (amounts []+96) := by
    change bill q p = bill m p+1 at price
    unfold Allows at *
    simp [totalAmount];omega
  apply Runs.earlier _ first
  apply (slots (lines := .Many) lo after (.inr rfl) empty grant).map
  intro y a es done
  have trip := done.restore base fresh
  refine ⟨⟨trip.toLive.close,{trip.toBase with },trip.progress,trip.filled,trip.opensBack,trip.depthBack⟩,
    done.written.seal free,?_⟩
  have used := done.paid
  change Paid q p _ _ _ _ at used
  change bill q p = bill m p+1 at price
  unfold Paid at *
  omega

end

/-! Callable reference checks and dispatch into a new supply or a selector. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m q : Parser} {xs : List Action} {b : Point} {e : Term}

theorem callable {n : raw.Node} (node : Saved r t (.node n) (.term e)) :
    ∃ x, raw.Tree.expr t n = .ok x ∧ expression.callable x.form = .ok (canCall e) := by
  obtain ⟨x,get,_,read⟩ := node.cell
  refine ⟨x,get,?_⟩
  generalize x.form = g at read ⊢
  cases e with
  | mk f s =>
    simp only [Syntax.Expression.form] at read
    cases read.read with
    | dot a arg b => cases arg <;> rfl
    | _ => rfl

theorem Cursor.claimed (h : Cursor w p v) :
    Reader.impl.owned v = .ok (decide (p.owned = some (w.s.word p.index).span.start)) := by
  rw [Reader.impl.owned,h.current,bind_ok,Recovery.samePlace,h.owned]

theorem postInvokes {op : Handler} (space : xs.length+1 ≤ Usize.max)
    (act : ∀ s t, parser.Stack.push s post = .ok t →
      Parser.postfix {m with stack := s} = op {q with stack := t}) :
    Invokes w m post xs q (post::xs) op := by
  intro s rest
  obtain ⟨t,put,stack⟩ := Machine.push rest post (by omega)
  exact ⟨t,stack,act s t put⟩

theorem postDone (h : Live w r p m)
    (node : Ready r m e)
    (act : ∀ s, Parser.postfix {m with stack := s} = .ok {m with stack := s}) :
    Runs w m p (post::xs) (pure e) xs (ResultOf w r m p (amount e+12) 400) :=
  .done (Steps.keep h.live (fun s _ => act s)) (.value _ _) (steady h node)

theorem postCall {i : Nat} {n : raw.Node}
    (args : Arguments w i) (lo : i ≤ positionOf p)
    (h : Live w r p m)
    (node : Saved r m.tree (.node n) (.term e))
    (budget : Allows w m p xs (amount e+12))
    (k : supplyStart (w.s.word p.index).kind = true)
    (go : Invokes w m post xs m (post::xs) (fun z => Parser.arguments z (.Call n))) :
    Suffix w r m p xs e
      (do let written ← arguments w.s
          Grammar.chained w.s (.call e written) e e.site.depth (w.s.word p.index).span) := by
  have allow : Allows w m p (post::xs) (amount e+0+6) := budget.small (by simp;omega)
  apply (args lo h (.callee node) k allow h.live go).map
  intro q a x got
  exact ⟨got.toResultOf.weaker (by omega) le_rfl,got.moved⟩

def Selector (w : SourceFile) (i : Nat) :=
  ∀ ⦃r p m xs e n⦄, i ≤ positionOf p → Live w r p m →
    Saved r m.tree (.node n) (.term e) → Allows w m p xs (amount e+12) →
    (w.s.word p.index).kind = .LBracket →
    Invokes w m post xs m (post::xs) (fun z => Parser.brackets z (some n)) →
    Suffix w r m p xs e
      (do let (_,items) ← brackets w.s
          Grammar.chained w.s (.project e items) e e.site.depth (w.s.word p.index).span)

end

end RustM3.Driver
