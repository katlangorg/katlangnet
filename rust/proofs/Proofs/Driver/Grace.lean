import Proofs.Driver.Actions
import Proofs.Driver.Markers

/-! Names and Grace expressions retain complete source readings across caller storage changes. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point}

variable {m q : Parser} {e : Term}

theorem Live.answer (h : Live w r p m) (o : Option raw.Node) :
    Live w r p {m with result := o} := {h with }

theorem Trip.answer (h : Trip w r m p q a) (o : Option raw.Node) :
    Trip w r m p {q with result := o} a := {h with toLive := h.toLive.answer _,toBase := {h.toBase with }}

theorem Trip.fromAnswer (h : Trip w r m p q a) (o : Option raw.Node) :
    Trip w r {m with result := o} p q a := {h with toBase := {h.toBase with }}

structure NameBuilt (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (q : Parser)
    (a : Point) (n : raw.Node) (e : Term) : Prop extends Trip w r m p q a where
  node : Saved r q.tree (.node n) (.term e)
  cost : bill q a + amount e ≤ bill m p + 5
  still : positionOf a = positionOf p

theorem savedName (m : Parser) (r : Mask) (loc : source.Span)
    (room : m.tree.nodes.val.length < Usize.max) :
    Saved r (yieldAt m (.Resolve loc) loc 0#usize room).tree (.node (Arena.fresh m.tree.nodes))
      (.term (located (.resolve loc) loc)) := by
  intro u hold
  exact .node (hold.nodes (Arena.newest m.tree.nodes ⟨.Resolve loc,some loc,some loc,0#usize⟩ room)) .resolve

theorem nameAmount (id : source.Span) : amount (located (.resolve id) id) = 1 :=
  by simp [located,termAmount,beneath,bulk_nil]

theorem graceAmount (e : Term) (i j : Nat) (loc : source.Span) :
    amount (located (.grace e i j) loc) = 1 + amount e :=
  by simp [located,termAmount,beneath,bulk_cons,bulk_nil];rfl

end

/-! Attached and detached Grace share the exact identifier span. Only a connected marked name gets a Grace node. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point}

variable {m q : Parser} {e : Term}

theorem newNode {f : raw.Form} {g : Syntax.Form} (h : Saved r m.tree (.form f) (.form g))
    (loc : source.Span) (k : Usize) (room : m.tree.nodes.val.length < Usize.max) :
    Saved r (yieldAt m f loc k room).tree (.node (Arena.fresh m.tree.nodes))
      (.term (.mk g (Syntax.atSpan loc k.val))) := by
  intro u hold
  exact .node (hold.nodes (Arena.newest m.tree.nodes ⟨f,some loc,some loc,k⟩ room))
    (Stable.grow h (posted f loc k room).toExtends hold)

theorem buildName (h : Live w r p m)
    (room : m.tree.nodes.val.length+2 ≤ Usize.max) (space : Space w p)
    (id : Token) (g : raw.Grace) (loc : source.Span) (tight : Bool) :
    ∃ (q : Parser) (a : Point), ∃ n e,
      (∀ s, Parser.reference {m with stack := s} id g loc tight = .ok (n,{q with stack := s})) ∧
      Read w (reference g.prefix.val g.suffix.val id.span loc tight) p a e ∧
      NameBuilt w r m p q a n e := by
  have one : m.tree.nodes.val.length < Usize.max := by omega
  let base := yieldAt m (.Resolve id.span) id.span 0#usize one
  let site := Arena.fresh m.tree.nodes
  let x := located (.resolve id.span) id.span
  have get : Saved r base.tree (.node site) (.term x) := savedName m r id.span one
  have trip : Trip w r m p base p := (Trip.refl h).emitted _ _ _ _
  have cost : bill base p = bill m p+1 := postedCost _ _ _ _
  have small : amount x = 1 := nameAmount _
  unfold reference
  cases tight with
  | false =>
    obtain ⟨n,issued,ok⟩ := trip.issue space (.DetachedGrace id.span) loc
    have result := Trip.fromReader trip.toLive ok (Ends.err _ _)
    refine ⟨_,_,site,x,?_,.view (.pass (.value _ _)),
      ((trip.trans result).answer m.result),get,?_,rfl⟩
    · intro s
      change Reader.error m.input _ _ = _ at issued
      simp [Parser.reference,Arena.emit _ _ _ _ one,issued,base,yieldAt,site]
    change bill base (said p _) + amount x ≤ _
    have plus : ∀ msg, bill base (said p msg) = bill base p+1 :=
      fun msg => by simp [bill,said,Nat.add_assoc]
    rw [plus,cost,small];omega
  | true =>
    have two : base.tree.nodes.val.length < Usize.max := by
      simp [base,yieldAt,Arena.list];omega
    by_cases zero : g.prefix.val = 0 ∧ g.suffix.val = 0
    · refine ⟨_,p,site,x,?_,?_,trip.answer m.result,get,?_,rfl⟩
      · intro s
        simp [Parser.reference,Arena.emit _ _ _ _ one,eqval,zero,base,yieldAt,site]
      · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,zero,and_self]
        exact .value _ _
      change bill base p + amount x ≤ _
      omega
    have form : Saved r base.tree (.form (.Grace site g))
        (.form (.grace x g.prefix.val g.suffix.val)) := fun _ hold => .grace (get hold)
    have node := newNode (m := base) form loc 0#usize two
    have done := trip.emitted (.Grace site g) loc 0#usize two
    refine ⟨_,p,_,located (.grace x g.prefix.val g.suffix.val) loc,?_,?_,
      done.answer m.result,node,?_,rfl⟩
    · intro s
      have ext := Arena.emit base.tree (.Grace site g) (some loc) 0#usize two
      simp only [base,yieldAt,site] at ext
      simp [Parser.reference,Arena.emit _ _ _ _ one,eqval,base,yieldAt,site,ext]
      intro l r; exact (zero ⟨l,r⟩).elim
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,zero]
      exact .value _ _
    change bill (yieldAt base (.Grace site g) loc 0#usize two) p + _ ≤ _
    rw [postedCost,cost,graceAmount,small];omega

end

/-! Trailing Grace and claiming a detached suffix before deciding the whole name. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

/-- The suffix scan starts immediately after a known identifier. The
run owns any detached marker, including its skipped spaces. -/
def suffixStep (m : Parser) (first : Token) (n : Usize) (tight : Bool) : Result Parser := do
  let (id,r) ← Reader.advance m.input
  let (suffix,q) ← Parser.tildes {m with input := r} id
  let y ← if suffix.attached then Result.ok q else do
    let a ← Reader.own q.input
    .ok {q with input := a}
  let span ← reader.through first.span suffix.last.span
  let (node,b) ← Parser.reference y id ⟨n,suffix.count⟩ span (tight && suffix.attached)
  .ok {b with result := some node}

theorem connected (w : SourceFile) {i : Nat} (pre : Usize) (loc : p.index = i+pre.val)
    (n : Nat) :
    (joint w.s (i+1) pre.val && joint w.s (p.index+1) n) =
      joint w.s (i+1) (pre.val+n) := by
  rw [jointAdd,show i+1+pre.val = p.index+1 by omega]

theorem afterIf {cond : Bool} {act : Judgement Unit} {α : Type} {sub : Judgement α} {x : α}
    (before : Read w (if cond then act else pure ()) p a ()) (next : Read w sub a b x) :
    Read w (if cond then (act >>= fun _ => sub) else sub) p b x := by
  have eq : (if cond then (act >>= fun _ => sub) else sub) =
      ((if cond then act else pure ()) >>= fun _ => sub) := by cases cond <;> rfl
  rw [eq]
  exact thenDo before next

theorem nameFinish (h : Live w r p m)
    (budget : Allows w m p xs 30) {i : Nat} (pre : Usize)
    (loc : p.index = i+pre.val) (idKind : (w.s.word p.index).kind = .Identifier) :
    ∃ q a e, (∀ s, suffixStep {m with stack := s} (w.s.word i) pre (joint w.s (i+1) pre.val) =
      .ok {q with stack := s}) ∧ Read w (variableRest w.s i) p a e ∧
        Finished w r m p 30 370 q a e ∧ positionOf p < positionOf a := by
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [idKind]
  have first := h.toAt.advance ne
  have shift : advancePoint w p = shifted p 1 := shiftOne ne (by simp [faultWeight,idKind])
  change At _ _ _ (advancePoint w p) _ at first
  rw [shift] at first
  obtain ⟨z,run,get,ok,count,last,tight,read⟩ := readTildes first m
  let n := tildeCount w.s (p.index+1)
  let a := shifted (shifted p 1) n
  let span := across (w.s.word i).span (w.s.previous a.index).span
  have get' (s : Stack) : Parser.tildes
      {m with stack := s,input := Recovery.consumed m.input (w.s.word p.index)}
      (w.s.word p.index) = .ok (run,{m with input := z,stack := s}) := by
    simpa only [shifted,previousAfter] using get s
  change run.count.val = n at count
  change run.attached = joint w.s (p.index+1) n at tight
  have takeId := eat w p
  rw [shift] at takeId
  have ends : Ends p a := by rw [show a = _ from shiftNext p n];exact shiftDone p _
  have advance : positionOf p < positionOf a := by simp [a,positionOf,shifted];omega
  have full := connected (p := p) w pre loc n
  have matchSite : run.last = w.s.previous a.index := last
  have decision :
      ∃ (v : Reader) (b : Point),
        (∀ s, (if run.attached then Result.ok {m with input := z,stack := s} else do
            let a ← Reader.own z
            .ok {m with input := a,stack := s}) = .ok {m with input := v,stack := s}) ∧
        At w r m.tree b v ∧ Ends p b ∧ positionOf b = positionOf a ∧
        bill m b = bill m p ∧ Space w b ∧
        Read w (if !joint w.s (p.index+1) n then claim w.s else pure ()) a b () := by
    have room : Space w a := budget.space (by decide)
    cases y : run.attached with
    | true =>
      rw [←tight,y];exact ⟨z,a,fun _ => rfl,ok,ends,rfl,rfl,room,.value _ _⟩
    | false =>
      obtain ⟨doIt,next⟩ := ok.own
      rw [←tight,y]
      exact ⟨_,ownedBy w a,fun _ => by simp [doIt],next,{ends with },rfl,rfl,room,own w a⟩

  obtain ⟨v,b,rawClaim,remain,endB,posB,costB,space,syntaxClaim⟩ := decision
  have trip := Trip.fromReader h remain endB
  have two : m.tree.nodes.val.length+2 ≤ Usize.max := by unfold Allows bill at budget;omega
  obtain ⟨q,c,idx,e,step,derived,done⟩ := buildName trip.toLive two space
    (w.s.word p.index) ⟨pre,run.count⟩ span (joint w.s (i+1) pre.val && run.attached)
  have progress : positionOf p < positionOf c := by rw [done.still,posB];exact advance
  have giveBack := (trip.trans done.toTrip).answer (some idx)
  refine ⟨_,_,e,?_,?_,⟨⟨giveBack,⟨idx,rfl,done.node⟩,?_⟩,fun _ => progress⟩,progress⟩
  · intro s
    have arranged := step s
    unfold span across at arranged
    simp [suffixStep,h.toCursor.advance,get',rawClaim,reader.through,matchSite,arranged]
  · unfold variableRest
    apply Derives.view
    dsimp only [join]
    have count' : p.index-i = pre.val := by omega
    rw [count']
    apply thenDo takeId
    apply thenDo read
    apply Derives.view
    dsimp only [join]
    rw [←loc]
    apply afterIf syntaxClaim
    dsimp only at derived
    rw [count,tight,full] at derived
    exact derived
  have cost := done.cost
  change bill q c + amount e ≤ bill m b + 5 at cost
  unfold Paid
  change bill q c + (amount e + bonus p c 370) ≤ _
  rw [bonus,ite_eq_left progress];omega

end

/-! Blame and ownership for a complete invalid run of tildes. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {b : Point}

theorem invalidGrace (h : At w r t p v) (first : Token) (space : Space w p) :
    let loc := across first.span (w.s.previous p.index).span
    let a := ownedBy w (said p (Grammar.report .InvalidGrace loc))
    ∃ b z, Reader.error v .InvalidGrace loc = .ok b ∧ Reader.own b = .ok z ∧
      At w r t a z ∧ Read w (badGrace w.s first) p a loc ∧ Ends p a := by
  dsimp only
  obtain ⟨n,get,ok⟩ := h.issue space .InvalidGrace (across first.span (w.s.previous p.index).span)
  obtain ⟨claim,final⟩ := ok.own
  exact ⟨_,_,get,claim,final,.view (.view (.pass (.view (.pass (.value _ _))))),
    le_rfl,le_rfl,by simp [ownedBy,said],by simp [ownedBy,said],rfl,rfl,rfl,rfl⟩

def pastTildes (w : SourceFile) (p : Point) :=
  shifted p (tildeCount w.s (p.index+1)+1)

theorem leadingTildes (h : At w r m.tree p m.input)
    (k : (w.s.word p.index).kind = .Tilde) :
    let a := pastTildes w p
    ∃ z run, (∀ s, Parser.tildes {m with stack := s,input := Recovery.consumed m.input (w.s.word p.index)} (w.s.word p.index) =
        .ok (run,{m with input := z,stack := s})) ∧
      At w r m.tree a z ∧ run.count.val = tildeCount w.s (p.index+1) ∧
      run.last = w.s.previous a.index ∧
      run.attached = joint w.s (p.index+1) run.count.val ∧
      Read w (tildes w.s) (advancePoint w p) a run.count.val ∧ positionOf p < positionOf a := by
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [k]
  have first := h.advance ne
  have loc : advancePoint w p = shifted p 1 := shiftOne ne (by simp [faultWeight,k])
  change At _ _ _ (advancePoint w p) _ at first
  rw [loc] at first
  obtain ⟨z,run,get,ok,count,last,tight,read⟩ := readTildes first m
  unfold pastTildes
  rw [←shiftNext]
  refine ⟨z,run,?_,ok,count,last,?_,?_,?_⟩
  · intro s
    simpa only [shifted,previousAfter] using get s
  · rw [count];exact tight
  · rw [count,loc];exact read
  simp [positionOf,shifted];omega

end

end RustM3.Driver
