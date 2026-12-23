import Proofs.Driver.PublishOpen

/-! Keep the original targets available while adding members to the temporary bundle. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v : Reader}

variable {x : Pat} {i : Nat}

variable {m q : Parser} {e : Term} {es : List Term} {n : raw.Node} {loc : source.Span}

variable {written : Option source.Span}

variable {src : raw.Bundle}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName}
  {loop : RebuildLoop} {test : InspectLoop}

open Machine (Steps)

variable {parent : Parser}

def writingOpen (zone : Zone) (ids : List raw.Group) (src : raw.Bundle) :=
  protect (zone.activeMask ids) (.items src)

structure ReadyOpen (w : SourceFile) (zone : Zone) (items : Items)
    (src : raw.Bundle) (ids : List raw.Group) (m : Parser) (p : Point) (prior : List Term) : Prop
    extends Live w (writingOpen zone ids src) p m where
  active : ∃ parent names, State w zone parent items ids names ∧ Base parent m ∧
    ¬existsAt parent.tree (.items src)
  written : WrittenItems (writingOpen zone ids src) m.tree src prior
  small : RowBound prior

theorem ReadyOpen.more (h : ReadyOpen w zone items src ids m p es)
    (trip : Trip w (writingOpen zone ids src) m p q a)
    (node : Saved (writingOpen zone ids src) q.tree (.node n) (.term e))
    (small : Bounded e) (room : amounts es < Usize.max) :
    ∃ t, raw.Tree.put q.tree src n = .ok t ∧
      ReadyOpen w zone items src ids {q with tree := t} a (es++[e]) ∧
      bill {q with tree := t} a = bill q a := by
  obtain ⟨parent,names,state,base,fresh⟩ := h.active
  obtain ⟨t,put,live,_,after,done,cost,_⟩ := extendItems trip.toLive
    (base.trans trip.toBase) fresh (.inr rfl) (h.written.grow trip.toBase.toExtends) room node
  exact ⟨_,put,⟨live,⟨parent,names,state,after,fresh⟩,done,
    h.small.add (consBound small (by simp [RowBound]))⟩,cost⟩

theorem ReadyOpen.post (h : ReadyOpen w zone items src ids m p es)
    (budget : Slack w m p (unitsFor items + openCharge es + 1))
    (copies : Rebuilds loop) (checks : Inspects test) (loc : source.Span) :
    ∃ q a, (∀ s, completeOpens w loop test (readyOpens zone items loc src) {m with stack := s} =
        .ok {q with stack := s}) ∧ PostedOpen w zone m p items loc es q a := by
  obtain ⟨parent,names,state,base,fresh⟩ := h.active
  have other : src ≠ zone.opens := by
    intro same
    obtain ⟨x,get,_⟩ := state.opened
    rw [same] at fresh
    exact fresh (List.getElem?_eq_some_iff.mp get).choose
  exact wrapTargets (state.grow base) (Live.close h.toLive)
    (h.written.weaken (Holds.now _ _) (Preserves.closing _ _ _) (fun _ x => x))
    other h.small budget copies checks loc

theorem ReadyOpen.reading (h : ReadyOpen w zone items src ids m p es)
    (done : At w (writingOpen zone ids src) m.tree a v) (move : Motion p a i) :
    ReadyOpen w zone items src ids {m with input := v} a es := by
  obtain ⟨parent,names,state,base,fresh⟩ := h.active
  exact ⟨h.toLive.reading done move.holes move.assignments,
    ⟨parent,names,state,{base with },fresh⟩,h.written,h.small⟩

end

/-! Credit each possible open path before checking its receiver. -/

section

variable {w : SourceFile} {p a : Point}

variable {i : Nat}

variable {m q y : Parser} {xs : List Action} {e b : Term} {es os : List Term}
  {loc : source.Span}

variable {src : raw.Bundle}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {b' : Point}

open Machine (Steps)

variable {c : Point}

def openBudget (items : Items) (es : List Term) := unitsFor items + openCharge es + 640

def DoneOpen (w : SourceFile) (zone : Zone) (m : Parser) (p : Point)
    (items : Items) (loc : source.Span) (prior : List Term)
    (q : Parser) (b : Point) (es : List Term) : Prop :=
  ∃ a next, Read w (openTail w.s zone items loc (prior ++ es)) b a next ∧
    OnRow w zone q a next ∧
    rowAt zone {items with opened := true} = rowAt zone next ∧
    p.index ≤ a.index ∧ mark p.used ≤ mark a.used ∧
    a.expected = p.expected ∧ a.nesting = p.nesting ∧
    Paid m p q a (openBudget items prior) (unitsFor next)

def OpenGoals (w : SourceFile) (i : Nat) :=
  ∀ {zone m p ids items loc src es xs}, i ≤ positionOf p →
    ReadyOpen w zone items src ids m p es → Allows w m p xs (openBudget items es) →
    Runs w m p (.Body (.Target (readyOpens zone items loc src))::xs)
      (part .opens) xs (DoneOpen w zone m p items loc es)

theorem PostedOpen.done (h : PostedOpen w zone q a items loc (os++[e]) y b')
    (progress : p.index ≤ a.index) (filled : mark p.used ≤ mark a.used)
    (opens : a.expected = p.expected) (level : a.nesting = p.nesting)
    (cost : Paid m p q a 66 (amount e)) :
    DoneOpen w zone m p items loc os y a [e] := by
  refine ⟨_,_,h.read,h.live,rfl,progress.trans h.progress,filled.trans h.filled,
    h.opens.trans opens,h.level.trans level,?_⟩
  have fee := h.cost
  rw [chargeNext] at fee
  unfold Paid at cost ⊢
  have le : positionOf a ≤ positionOf b' := Nat.add_le_add h.progress h.filled
  simp only [openAfter,openBudget,unitsFor,amounts_append]
  omega

theorem doneEarlier (read : DoneOpen w zone q a items loc (os++[e]) y b' es)
    (progress : p.index ≤ a.index) (filled : mark p.used ≤ mark a.used)
    (opens : a.expected = p.expected) (level : a.nesting = p.nesting)
    (cost : Paid m p q a (openBudget items os) (openBudget items (os++[e]))) :
    DoneOpen w zone m p items loc os y b' (e::es) := by
  obtain ⟨c,next,rule,done,eq,le,fill,end',depth,price⟩ := read
  rw [List.append_assoc,List.singleton_append] at rule
  refine ⟨_,_,rule,done,eq,progress.trans le,filled.trans fill,end'.trans opens,depth.trans level,?_⟩
  exact cost.trans price (Nat.add_le_add progress filled) (Nat.add_le_add le fill) (by omega)

end

/-! The load callee inserted by bare URL syntax has no invented source location. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point}

variable {x : Pat}

variable {m q y : Parser} {e : Term} {f : Syntax.Form} {id : source.Span}

variable {args : Option (List Term)} {arg : Option raw.Bundle}

variable {src : raw.Bundle} {k : Usize}

variable {list : OpenList}

open Machine (Steps)

def loadName : Term := .mk .load ⟨none,none,0⟩

def addURL (t : raw.Tree) (room : t.nodes.val.length < Usize.max) : raw.Tree :=
  {t with nodes := Arena.snoc t.nodes ⟨.Load,none,none,0#usize⟩ room}

theorem emitLoad (h : Live w r p m)
    (room : m.tree.nodes.val.length < Usize.max) :
    let q := {m with tree := addURL m.tree room}
    Live w r p q ∧ Base m q ∧ Saved r q.tree (.node (Arena.fresh m.tree.nodes)) (.term loadName) ∧
      bill q p = bill m p+1 := by
  let x : raw.Expr := ⟨.Load,none,none,0#usize⟩
  have grow : Extends m.tree (addURL m.tree room) := nodeGrowth x room
  have keep := supports grow r
  refine ⟨?_,⟨grow,fun _ _ g => g,fun _ _ g => g⟩,?_,?_⟩
  · apply h.transport keep (.refl _ _) rfl
    intro k hit
    have := h.ownedSlots k hit
    cases k <;> exact this
  · intro u hold
    exact .node (hold.nodes (Arena.newest _ x room)) .load
  simp [bill,addURL,Arena.list];omega

def useURL (m : Parser) (arg : raw.Bundle) (id : source.Span) : Result Parser := do
  let (callee,u) ← raw.Tree.emit m.tree .Load none 0#usize
  parser.expression.Parser.yield_node {m with tree := u} (.Call callee arg) id 0#usize

theorem callURL (h : Live w r p m) (args : Saved r m.tree (.bundle src) (.rows [e]))
    (room : m.tree.nodes.val.length+2 ≤ Usize.max) (id : source.Span) :
    ∃ q, (∀ s, useURL {m with stack := s} src id = .ok {q with stack := s}) ∧
      Live w r p q ∧ Base m q ∧ Ready r q (located (.call loadName [e]) id) ∧
      bill q p = bill m p+2 := by
  have fit : m.tree.nodes.val.length < Usize.max := by omega
  obtain ⟨next,base,read,fee⟩ := emitLoad h fit
  let y := {m with tree := addURL m.tree fit}
  have space : y.tree.nodes.val.length < Usize.max := by
    simp [y,addURL,Arena.list];omega
  let f := raw.Form.Call (Arena.fresh m.tree.nodes) src
  have body : Saved r y.tree (.form f) (.form (.call loadName [e])) :=
    fun _ hold => .call (read hold) (args.grow base.toExtends hold)
  refine ⟨_,?_,next.emit f id 0#usize space,base.trans (posted f id 0#usize space),
    Saved.emit (m := y) body id 0#usize space,?_⟩
  · intro s
    rw [useURL,Arena.emit _ _ _ _ fit,bind_ok]
    exact Machine.yieldNode {y with stack := s} f id 0#usize space
  rw [postedCost,fee]

end

/-! Preserve string fault provenance through the implicit load. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {x : Pat}

variable {m q y : Parser} {xs : List Action} {e b : Term} {f : Syntax.Form} {target : raw.Node}
  {id : source.Span}

variable {args : Option (List Term)} {span : Option source.Span}

variable {ns : List raw.Node}

variable {list : OpenList} {b' : Point}

open Machine (Steps)

def readURL (m : Parser) : Result Parser := do
  let (t,r) ← Reader.advance m.input
  let f ← parser.grammar.text_form t
  let (url,t₁) ← raw.Tree.emit m.tree f (some t.span) 0#usize
  let (arguments,t₂) ← raw.Tree.bundle t₁
  let t₃ ← raw.Tree.put t₂ arguments url
  useURL {m with input := r,tree := t₃} arguments t.span

theorem readLiteralURL (h : Live w r p m)
    (tok : (w.s.word p.index).kind = .StringLiteral)
    (budget : Allows w m p xs 64) :
    ∃ q a e, (∀ s, readURL {m with stack := s} = .ok {q with stack := s}) ∧
      Read w (Grammar.target w.s) p a e ∧ ResultOf w r m p 64 0 q a e := by
  let t := w.s.word p.index
  obtain ⟨id,text⟩ := (valid w p.index).2 tok
  have ne : t.kind ≠ .EndOfFile := by simp [t,tok]
  have fit : m.tree.nodes.val.length < Usize.max := budget.nodes (by decide)
  let f := raw.Form.Text id t.fault.isSome
  let g := Syntax.Form.string id t.fault.isSome
  let u := Machine.take m t
  let a := advancePoint w p
  let y := Machine.yieldAt u f t.span 0#usize fit
  have trip : Trip w r m p y a := (fromWord h ne).emitted f t.span 0#usize fit
  have form : Saved r u.tree (.form f) (.form g) := fun _ _ => .string
  have node := newNode (m := u) form t.span 0#usize fit
  obtain ⟨b,v,x,alloc,put,live,base,args,fee,ns⟩ :=
    oneItem trip.toLive (budget.bundles (by decide)) node
  have room : x.nodes.val.length+2 ≤ Usize.max := by
    rw [ns]
    simp [y,Machine.yieldAt,Arena.list,u,Machine.take]
    unfold Allows bill at budget;omega
  obtain ⟨q,run,ok,big,ready,price⟩ := callURL live args room t.span
  refine ⟨q,a,_,?_,?_,⟨ok,trip.toBase.trans (base.trans big),trip.progress,trip.filled,
    trip.opensBack,trip.depthBack⟩,ready,?_⟩
  · intro s
    have read : parser.grammar.text_form t = .ok f := by
      simp [parser.grammar.text_form,f,t,text,core.option.Option.is_some]
    have advance : Reader.advance m.input = .ok (t,u.input) := h.toCursor.advance
    simp [readURL,advance,read,Arena.emit _ _ _ _ fit]
    change (do
      let (b',v') ← raw.Tree.bundle y.tree
      let x' ← raw.Tree.put v' b' (Arena.fresh u.tree.nodes)
      useURL {m with input := u.input,tree := x',stack := s} b' t.span) = _
    simp [alloc,put]
    exact run s
  · unfold Grammar.target
    apply Read.seq (look _ _)
    simp only [tok,ne_eq,not_true_eq_false,↓reduceIte]
    unfold literal
    rw [tok,text]
    exact .view (.pass (.value _ _))
  · have cost : bill y a = bill m p+1 := postedCost f t.span 0#usize fit
    have size : amount (located (.call loadName [located g t.span]) t.span) = 3 := by
      simp [located,loadName,g,join_mass,beneath,terms,bulk_cons,bulk_nil,amount,walk]
    simp only [Paid,bonus,ite_self,price,fee,cost]
    change (bill m p+1+1+2+(amount (located (.call loadName [located g t.span]) t.span)+0) : Nat) ≤ _
    omega

end

/-! A non-string open target uses the ordinary expression parser. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {i : Nat}

variable {m q : Parser} {xs ys : List Action} {e : Term} {target : raw.Node}

variable {k : Usize}

variable {list : OpenList}

open Machine (Steps)

def readOpenItem (m : Parser) : Result Parser := do
  let string ← Reader.is m.input .StringLiteral
  if string then readURL m
  else Parser.expression m (.Expression 0#usize)

theorem askTarget (w : SourceFile) (m : Parser)
    (room : xs.length < Usize.max) (list : OpenList) :
    Invokes w m (.Body (.Target list)) xs m (.Body (.More list)::xs) readOpenItem := by
  intro s rest
  obtain ⟨t,put,stack⟩ := Machine.push rest (.Body (.More list)) room
  refine ⟨t,stack,?_⟩
  simp only [Machine.dispatch,Parser.parse_body,Parser.open_target,Parser.body,put,bind_ok]
  rfl

theorem readTarget (expr : Expressions w i) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p xs 66) (list : OpenList) :
    Runs w m p (.Body (.Target list)::xs) (Grammar.target w.s) (.Body (.More list)::xs)
      (fun q a e => ResultOf w r m p 64 0 q a e ∧ Bounded e) := by
  have room := budget.slots (k := 2) (by decide)
  have ask := askTarget (xs := xs) w m (by omega) list
  by_cases tok : (w.s.word p.index).kind = .StringLiteral
  · obtain ⟨q,a,e,run,read,done⟩ := readLiteralURL h tok (budget.small (ys := xs) (by omega))
    refine .done (ask.keep h.live ?_) read
      ⟨done,(Driver.boundedTarget w.s).holds (everyBound w.s) read⟩
    intro s
    simp [readOpenItem,h.check,tok,run]
  have step : Steps w.text m (.Body (.Target list)::xs) m
      (.Expr (.Expression 0#usize):: .Body (.More list)::xs) := by
    apply ask.finish h.live _ (by simp;omega)
    intro s
    simp [readOpenItem,h.check,tok]
  apply Runs.earlier _ step
  unfold Grammar.target
  apply follows (look _ _)
  rw [ite_eq_left tok]
  have grant : Allows w m p (.Body (.More list)::xs) 64 := budget.small (by simp)
  have result := expr 0#usize lo h grant
  cases result with
  | done step read done =>
    exact .done step read ⟨done.toResultOf.weaker le_rfl (by decide),
      Produces.holds (P := Bounded) (everyBound w.s) read (givenPart fun _ next => next)⟩
  | halt step quit dead nums => exact .halt step quit dead nums

end

end RustM3.Driver
