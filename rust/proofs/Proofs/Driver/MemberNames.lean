import Proofs.Driver.Bundles
import Proofs.Driver.Grace

/-! Maximal detached star runs and misplaced trailing Grace markers. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {xs : List Action} {e : Term}

def nextStar (s : Source) (used : Option source.Offset) (i : Nat) :=
  (s.word i).kind == .Star && s.same i && s.spreads i used

def spreadEnd (s : Source) (p : Point) :=
  if (s.before p.index).kind = .Bad ∧ p.used = some (s.before p.index).span.start
  then s.before p.index else s.previous p.index

theorem Cursor.spreadEnd (h : Cursor w p v) :
    layout.Tape.operand_end v.tape v.at v.fill = .ok (Driver.spreadEnd w.s p) := by
  have before := h.real.before h.le
  have prev := h.real.previous h.le
  rw [h.real.toAligned.endOfOperand,Layout.Aligned.operand,←before,←prev,h.standIn,h.clock]
  rfl

theorem spreadRun (p : Point) (v : Reader) (h : At w r t p v) :
    ∃ z, Parser.postfix_spread_loop v = .ok z ∧ At w r t
      (shifted p (runLength w.s p.index (nextStar w.s p.used))) z := by
  cases test : nextStar w.s p.used p.index with
  | false =>
    rw [runStop test,shiftStart]
    refine ⟨v,?_,h⟩
    rw [Parser.postfix_spread_loop];simp [nextStar] at test
    simp [h.check,h.line,Reader.spread,h.spreads]
    grind
  | true =>
    have on := test
    simp [nextStar] at on
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [on]
    have range := h.more ne
    have child := h.advance ne
    rw [shiftOne ne (by simp [faultWeight,on])] at child
    obtain ⟨z,step,ok⟩ := spreadRun _ _ child
    rw [runMore range test,←shiftNext]
    refine ⟨z,?_,ok⟩
    rw [Parser.postfix_spread_loop]
    simp [h.check,on,h.line,Reader.spread,h.spreads,h.toCursor.advance,step]
termination_by w.s.page.words.length - p.index
decreasing_by simp only [shifted];omega

theorem postfixGrace (h : Live w r p m)
    (base : Ready r m e) (space : Space w p) (k : (w.s.word p.index).kind = .Tilde)
    (go : Invokes w m post xs m (post :: xs) Parser.reject_grace) :
    Suffix w r m p xs e (do
      let _ ← consume w.s
      let _ ← tildes w.s
      let _ ← badGrace w.s (w.s.word p.index)
      pure e) := by
  let a := pastTildes w p
  obtain ⟨z,run,first,after,count,last,tight,read,adv⟩ := leadingTildes h.toAt k
  obtain ⟨v,u,invalid,own,final,report',end'⟩ := invalidGrace after (w.s.word p.index) space
  apply follows (eat w p)
  apply follows read
  apply follows report'
  refine .done (go.keep h.live ?_) (.value _ _)
    (suffixKept h base final ⟨Nat.le_add_right _ _,le_rfl,end'.notified,end'.cost,
      rfl,rfl,rfl,rfl⟩ adv)
  intro s
  dsimp only [across] at invalid
  simp [Parser.reject_grace,h.toCursor.advance,first,last,reader.through,invalid,own]

end

/-! A member spelling is preserved separately from the fallback expression, including any Grace prefix. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m q : Parser} {b : Point}

abbrev Fallback := Option (source.Span × raw.Node)
abbrev FallbackTerm := Option (source.Span × Term)

inductive Picked (w : SourceFile) (r : Mask) (m : Parser) (p : Point) :
    Parser → Point → Fallback → FallbackTerm → Prop where
  | absent {q : Parser} {a : Point} : Trip w r m p q a → q.result = m.result → bill q a ≤ bill m p+1 →
    Picked w r m p q a none none
  | found {q : Parser} {a : Point} {n x} (id : source.Span) : Trip w r m p q a →
      Saved r q.tree (.node n) (.term x) → bill q a + amount x ≤ bill m p+5 →
      Picked w r m p q a (some (id,n)) (some (id,x))

def chooseName (k : Usize) (first : Token) (tight : Bool) (m : Parser) :
    Result (Fallback × Parser) := do
  let (id,r) ← Reader.advance m.input
  let s ← reader.through first.span id.span
  let (fallback,z) ← Parser.reference {m with input := r} id ⟨k,0#usize⟩ s tight
  Result.ok (some (id.span,fallback),z)

theorem foundMember (h : Live w r p m)
    (room : m.tree.nodes.val.length+2 ≤ Usize.max) (space : Space w p)
    (k : (w.s.word p.index).kind = .Identifier)
    (i : Nat) (n : Usize) (le : p.index = i+n.val) :
    ∃ (q : Parser) (a : Point) (raw : Fallback) (term : FallbackTerm),
      (∀ s, chooseName n (w.s.word i) (joint w.s (i+1) n.val) {m with stack := s} =
        .ok (raw,{q with stack := s})) ∧
      Read w (memberRest w.s i) p a term ∧ Picked w r m p q a raw term := by
  let t := w.s.word p.index
  have trip := fromWord h (by simp [k])
  obtain ⟨q,a,j,x,step,derived,done⟩ := buildName trip.toLive room space t ⟨n,0#usize⟩
    (across (w.s.word i).span t.span) (joint w.s (i+1) n.val)
  refine ⟨q,a,_,_,?_,?_,.found t.span (trip.trans done.toTrip) done.node done.cost⟩
  · intro s
    have act := step s
    simp only [Machine.take,t,across] at act
    simp [chooseName,h.toCursor.advance,reader.through,act,t]
  unfold memberRest
  apply Derives.view
  dsimp only [join]
  rw [ite_eq_right (not_not.mpr k)]
  apply Derives.view
  dsimp only [join]
  rw [show p.index-i = n.val by omega]
  exact thenDo (eat w p) (thenDo derived (.value _ _))

def noMember (m : Parser) : Result (Fallback × Parser) := do
  let (o,r) ← Reader.stand_in m.input none
  if core.option.Option.is_none o then
    let a ← Reader.here r .MissingMember
    let b ← Reader.own a
    Result.ok (none,{m with input := b})
  else Result.ok (none,{m with input := r})

end

/-! A missing member consumes only its substituted bad unit, or reports the absent identifier and claims the site. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {m q : Parser}

theorem missingMember (h : Live w r p m)
    (space : Space w p) (k : (w.s.word p.index).kind ≠ .Identifier) (i : Nat) :
    ∃ (q : Parser) (a : Point),
      (∀ s, noMember {m with stack := s} = .ok (none,{q with stack := s})) ∧
      Read w (memberRest w.s i) p a none ∧ Picked w r m p q a none none := by
  obtain ⟨step,ok⟩ := h.fill none
  have act := substitute w p none
  cases sub : replacement w p none with
  | none =>
    rw [sub] at step act
    obtain ⟨n,error,report⟩ := h.issue space .MissingMember (w.s.word p.index).span
    obtain ⟨own,final⟩ := report.own
    have trip := Trip.fromReader h final
      ⟨le_rfl,le_rfl,by simp [ownedBy,said],by simp [ownedBy,said],rfl,rfl,rfl,rfl⟩
    refine ⟨_,_,?_,?_,.absent trip rfl (by rw [billInput]; exact (billError m p _).le)⟩
    · intro s
      simp [noMember,step,Recovery.fillIn,core.option.Option.is_none,Reader.here,h.current,error,own]
    unfold memberRest
    apply Derives.view
    dsimp only [join]
    rw [ite_eq_left k]
    apply thenDo act
    exact .view (.view (.pass (.view (.pass (.value _ _)))))
  | some bad =>
    rw [sub] at step act ok
    have trip := Trip.fromReader h ok ⟨le_rfl,mark_step sub,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩
    refine ⟨_,_,?_,?_,.absent trip rfl (Nat.le_succ _)⟩
    · intro s
      simp [noMember,step,core.option.Option.is_none]
    unfold memberRest
    apply Derives.view
    dsimp only [join]
    rw [ite_eq_left k]
    apply thenDo act
    exact .value _ _

theorem plainMember (h : Live w r p m)
    (room : m.tree.nodes.val.length+2 ≤ Usize.max) (space : Space w p)
    (dot : Token) (plain : ¬((w.s.word p.index).kind = .Tilde ∧ adjacent dot (w.s.word p.index))) :
    ∃ (q : Parser) (a : Point) (raw : Fallback) (term : FallbackTerm),
      (∀ s, Parser.dot_name {m with stack := s} dot = .ok (raw,{q with stack := s})) ∧
      Read w (memberName w.s dot) p a term ∧ Picked w r m p q a raw term := by
  have init : ∀ t a, Read w (memberRest w.s p.index) p a t → Read w (memberName w.s dot) p a t := by
    intro t a g
    unfold memberName
    apply Derives.view
    dsimp only [join]
    rw [ite_eq_right plain];exact g
  by_cases id : (w.s.word p.index).kind = .Identifier
  · obtain ⟨q,a,raw,term,step,read,done⟩ := foundMember h room space id p.index 0#usize (by simp)
    refine ⟨q,a,raw,term,?_,init _ _ read,done⟩
    intro s
    simpa [Parser.dot_name,h.current,Layout.sameKind,id,h.check,chooseName,joint] using step s
  obtain ⟨q,a,step,read,done⟩ := missingMember h space id p.index
  refine ⟨q,a,none,none,?_,init _ _ read,done⟩
  intro s
  have small := step s
  simp [noMember] at small
  by_cases mark : (w.s.word p.index).kind = .Tilde
  · have detached := fun yes => plain ⟨mark,yes⟩
    simp [Parser.dot_name,h.current,Layout.sameKind,mark,h.check,adjacency,
      show ¬ (dot.span.end.val = (w.s.word p.index).span.start.val) from fun eq => detached (by simp [adjacent,eq])]
    exact small
  simp [Parser.dot_name,h.current,Layout.sameKind,mark,h.check,id];exact small

end

/-! Member markers attach to the dot and the identifier. A broken run reports its own full extent. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q : Parser} {b : Point}

theorem firstJoint (s : Source) (i n : Nat)
    (tight : adjacent (s.previous i) (s.word i) = true) :
    joint s (i+1) n = (joint s i n && adjacent (s.previous (i+n)) (s.word (i+n))) := by
  rw [←jointStep,Nat.add_comm n 1,jointAdd]
  simp [joint,List.range'_succ,tight]

theorem memberPick (h : Live w r p m)
    (room : m.tree.nodes.val.length+2 ≤ Usize.max) (space : Space w p) :
    let dot := w.s.previous p.index
    ∃ (q : Parser) (a : Point) (raw : Fallback) (term : FallbackTerm),
      (∀ s, Parser.dot_name {m with stack := s} dot = .ok (raw,{q with stack := s})) ∧
      Read w (memberName w.s dot) p a term ∧ Picked w r m p q a raw term := by
  let dot := w.s.previous p.index
  let first := w.s.word p.index
  by_cases tight : first.kind = .Tilde ∧ adjacent dot first
  · let count := tildeCount w.s p.index
    let a := shifted p count
    obtain ⟨z,run,step,ok,eq,last,connected,read⟩ := readTildes h.toAt m
    have trip := Trip.fromReader h ok (shiftDone p count)
    have next : Live w r a {m with input := z} := trip.toLive
    have check := next.check .Identifier
    have line := next.line
    have marker : (w.s.word p.index).kind = .Tilde := tight.1
    have attached : lexer.attached (w.s.previous p.index) (w.s.word p.index) = .ok true :=
      (adjacency _ _).trans (congrArg Result.ok tight.2)
    have begin' : ∀ b term, Read w
        (if (w.s.word a.index).kind ≠ .Identifier ∨ w.s.same a.index = false then
          do let _ ← badGrace w.s first; pure none
        else memberRest w.s p.index) a b term →
        Read w (memberName w.s dot) p b term := by
      intro b term result
      unfold memberName
      apply Derives.view
      dsimp only [join]
      rw [ite_eq_left tight]
      apply thenDo read
      exact .view (.view result)
    by_cases bad : (w.s.word a.index).kind ≠ .Identifier ∨ w.s.same a.index = false
    · obtain ⟨v,u,invalid,own,final,report',end'⟩ := invalidGrace next.toAt first space
      have done := trip.trans (Trip.fromReader next final end')
      refine ⟨_,_,none,none,?_,begin' _ _ ?_,.absent done rfl ?_⟩
      · intro s
        dsimp only [first,across] at invalid
        have prev : run.last = w.s.previous a.index := last
        simp [Parser.dot_name,h.current,Layout.sameKind,marker,attached,step,check,line,prev,
          reader.through,invalid,own]
        split_ifs <;> grind
      · rw [ite_eq_left bad]
        exact thenDo report' (.value _ _)
      exact (billError m p _).le
    have id : (w.s.word a.index).kind = .Identifier := by grind
    have same : w.s.same a.index = true := by grind
    obtain ⟨q,b,raw,term,get,derived,picked⟩ := foundMember next room space id p.index run.count
      (by rw [eq];rfl)
    refine ⟨q,b,raw,term,?_,begin' _ _ (by rw [ite_eq_right bad];exact derived),?_⟩
    · intro s
      have used := get s
      have prefix' : joint w.s (p.index+1) run.count.val =
          (run.attached && adjacent run.last (w.s.word a.index)) := by
        rw [eq,firstJoint _ _ _ tight.2,←connected,last];rfl
      rw [prefix',chooseName] at used
      have current := next.current
      dsimp only at current check line
      have equal : (w.s.previous p.index).span.end.val = (w.s.word p.index).span.start.val :=
        of_decide_eq_true tight.2
      simp [Parser.dot_name,h.current,Layout.sameKind,marker,step,check,line,id,same,current,adjacency,equal]
      cases c : run.attached <;> simp [c,adjacent] at used ⊢ <;> exact used
    cases picked with
    | absent back result cost => exact .absent (trip.trans back) result cost
    | found id back node cost => exact .found id (trip.trans back) node cost
  exact plainMember h room space dot tight

end

/-! At a line boundary the declaration decision precedes the attempt to consume a member name. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {z : Reader}

variable {m : Parser} {b : Point} {e : Term}

def atDeclaration (dot : Token) (m : Parser) : Result Parser := do
  let (o,r) ← Reader.stand_in m.input none
  let r' ← if core.option.Option.is_none o then do
      let line ← Reader.same_line r
      Reader.error r (.DeclarationMember line) dot.span
    else Result.ok r
  let z ← Reader.own r'
  Result.ok {m with input := z}

def supplyFor (n : raw.Node) (dot : Token) (id : source.Span) (fallback : raw.Node)
    (m : Parser) : Result Parser := do
  let e ← raw.Tree.expr m.tree n
  let supply := match e.form with
    | .Spread .. => Supply.SpreadReceiver n fallback dot.span
    | _ => .Member n id fallback dot.span
  let start ← Parser.call_start m
  if start then Parser.arguments m supply
  else Parser.complete_call m supply none dot.span

def atMember (n : raw.Node) (dot : Token) (m : Parser) : Result Parser := do
  let (key,z) ← Parser.dot_name m dot
  match key with
  | none => Result.ok z
  | some (id,f) => supplyFor n dot id f z

theorem dotChoice (h : Cursor w p m.input) (n : raw.Node) (dot : Token) :
    Parser.dot m n dot =
      if declarationAhead w.s p.index then atDeclaration dot m else atMember n dot m := by
  have eq : ∀ (z : Parser) (id : source.Span) (f : raw.Node),
      (do
        let e ← raw.Tree.expr z.tree n
        let b ← match e.form with
          | .Spread .. => Result.ok true
          | _ => Result.ok false
        let supply ← if b then Result.ok (Supply.SpreadReceiver n f dot.span)
          else Result.ok (Supply.Member n id f dot.span)
        let start ← Parser.call_start z
        if start then Parser.arguments z supply
        else Parser.complete_call z supply none dot.span) = supplyFor n dot id f z := by
    intro z id f
    unfold supplyFor
    congr 1
    funext x
    cases x.form <;> simp
  simp [Parser.dot,h.line,h.leads,h.declares,atDeclaration,atMember,declarationAhead]
  split_ifs <;> first | rfl | grind

theorem protectedMember (h : Live w r p m)
    (space : Space w p) (dot : Token) :
    ∃ (z : Reader) (a : Point),
      (∀ s, atDeclaration dot {m with stack := s} = .ok {m with stack := s,input := z}) ∧
      Read w (do
        if (← Grammar.substitute w.s).isNone then
          issue (.DeclarationMember (w.s.same p.index)) dot.span
        claim w.s) p a () ∧ At w r m.tree a z ∧ Ends p a := by
  obtain ⟨step,ok⟩ := h.fill none
  have derived := substitute w p none
  cases sub : replacement w p none with
  | none =>
    rw [sub] at step derived
    obtain ⟨n,error,report⟩ := h.issue space (.DeclarationMember (w.s.same p.index)) dot.span
    obtain ⟨own,final⟩ := report.own
    refine ⟨_,_,?_,?_,final,le_rfl,le_rfl,by simp [ownedBy,said],
      by simp [ownedBy,said],rfl,rfl,rfl,rfl⟩
    · intro s
      simp [atDeclaration,step,Recovery.fillIn,h.line,error,own]
    apply thenDo derived
    exact .view (.pass (.view (.pass (.value _ _))))
  | some bad =>
    rw [sub] at step derived ok
    obtain ⟨own,final⟩ := ok.own
    refine ⟨_,_,?_,?_,final,le_rfl,mark_step sub,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩
    · intro s
      simp [atDeclaration,step,own]
    apply thenDo derived
    exact .view (.pass (.value _ _))

end

end RustM3.Driver
