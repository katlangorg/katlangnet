import Proofs.Driver.Brackets
import Proofs.Driver.ComparisonLoop
import Proofs.Driver.MemberNames
import Proofs.Driver.Bundles
import Proofs.Driver.ListItems

/-! The dot claims its place without taking a later declaration. A member can carry a separate Grace-marked fallback. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

theorem chooseSeq {α β : Type} (c : Prop) [Decidable c] (x y : Judgement α)
    (f : α → Judgement β) :
    ((if c then x else y) >>= f) = (if c then x >>= f else y >>= f) := by
  split <;> rfl

theorem postfixDot {i : Nat} {n : raw.Node} (args : Arguments w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m)
    (base : Ready r m e) (left : Saved r m.tree (.node n) (.term e))
    (budget : Allows w m p xs (amount e+12)) (k : (w.s.word p.index).kind = .Dot)
    (go : Invokes w m post xs (Machine.take m (w.s.word p.index)) (post::xs)
      (fun z => Parser.dot z n (w.s.word p.index))) :
    Suffix w r m p xs e (Grammar.member w.s e) := by
  let t := w.s.word p.index
  let q := Machine.take m t
  let a := advancePoint w p
  have ne : t.kind ≠ .EndOfFile := by simp [t,k]
  have trip := fromWord h ne
  have adv : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  have cost : Paid m p q a (amount e+12) (amount e+120) := trip.incurs adv (by
    change bill m p+_ ≤ _;omega)
  have allow : Allows w q a xs (amount e+120) :=
    budget.after cost adv.le trip.limit (by omega)
  have state : Live w r a q := trip.toLive
  have dot : w.s.previous a.index = t := by
    have eq : a.index = p.index+1 := by simp [a,advancePoint,Point.advance,k]
    rw [eq,previousAfter]
  unfold Suffix Grammar.member
  apply follows (eat w p)
  apply Runs.inspect
  dsimp only [join]
  by_cases decl : declarationAhead w.s a.index
  · rw [ite_eq_left decl]
    obtain ⟨z,b,step,derived,ok,ends⟩ := protectedMember state (allow.space (by omega)) t
    have reach : Invokes w m post xs q (post::xs) (atDeclaration t) := by
      apply go.change;intro s
      rw [dotChoice (m := {q with stack := s}) state.toCursor,ite_eq_left decl]
    have over := trip.trans (Trip.fromReader state ok ends)
    refine .done (reach.keep h.live step) ?_
      (suffixKept h base ok ⟨over.progress,over.filled,ends.notified,ends.cost,ends.opens,ends.level,ends.holes,ends.assignments⟩
        (adv.trans_le (Trip.fromReader state ok ends).forward))
    have returned := thenDo (f := fun _ => pure e) derived (Derives.value _ _)
    simp only [seqAssoc,chooseSeq] at returned
    exact returned
  rw [ite_eq_right decl]
  have reach : Invokes w m post xs q (post::xs) (atMember n t) := by
    apply go.change;intro s
    rw [dotChoice (m := {q with stack := s}) state.toCursor,ite_eq_right decl]
  have room : q.tree.nodes.val.length+2 ≤ Usize.max := by unfold Allows bill at allow;omega
  obtain ⟨y,b,raw,term,get,read,picked⟩ := memberPick state room (allow.space (by omega))
  rw [dot] at get read
  apply follows read
  cases picked with
  | absent next result spent =>
    refine .done (reach.keep (y := y) h.live ?_) (.value _ _) (suffixPaid h ne (fee := 1) ?_ (by decide))
    · intro s
      simp [atMember,get]
    refine ⟨next,?_,?_⟩
    · obtain ⟨j,last,node⟩ := base
      exact ⟨j,result.trans last,next.saved node⟩
    change Paid q a y b (amount e+1) _
    simp [Paid,bonus];omega
  | @found j x id next node spent =>
    have call : Invokes w m post xs y (post::xs) (supplyFor n t id j) := by
      apply reach.change;intro s
      simp [atMember,get]
    have paid : Paid q a y b 5 (amount x) := by unfold Paid;omega
    have reserve : Allows w y b (post::xs) (amount e+amount x+6) :=
      allow.after paid next.forward next.limit (by simp;omega)
    have completed := memberCall args (toNext lo (adv.trans_le next.forward))
      next.toLive (next.saved left) node id t reserve h.live call
    refine completed.map ?_
    intro z c y' made
    apply suffixPaid h ne (fee := 12) _ (by decide)
    refine ⟨next.trans made.toTrip,made.placed,?_⟩
    exact paid.trans made.paid next.forward made.forward (by simp [bonus];omega)

end

/-! A spread consumes a star at an exact offset. The alternative keeps the base and records one diagnostic for the run. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

theorem postfixSpread {n : raw.Node} (h : Live w r p m)
    (base : Ready r m e) (saved : Saved r m.tree (.node n) (.term e))
    (room : m.tree.nodes.val.length < Usize.max) (space : Space w p)
    (k : (w.s.word p.index).kind = .Star)
    (go : Invokes w m post xs m (post :: xs) (fun u => Parser.postfix_spread u n)) :
    Suffix w r m p xs e (postfixStar w.s p e) := by
  let t := w.s.word p.index
  let q := Machine.take m t
  let a := advancePoint w p
  have ne : t.kind ≠ .EndOfFile := by simp [t,k]
  have trip := fromWord h ne
  have adv : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  have attach : lexer.attached (spreadEnd w.s p) t = .ok (Grammar.adjacent (spreadEnd w.s p) t) :=
    adjacency _ _
  unfold Suffix postfixStar
  apply follows (eat w p)
  dsimp only
  by_cases tight : Grammar.adjacent (spreadEnd w.s p) t = true
  · erw [ite_eq_left tight]
    obtain ⟨x,cell,site,read⟩ := saved.cell
    have form : Saved r m.tree (.form (.Spread n t.span)) (.form (.spread e t.span)) :=
      fun _ hold => .spread (saved hold)
    have made := formChain trip.toLive room space saved form x.chain t.span
    have reach : Invokes w m post xs q (post::xs)
        (fun y => Parser.chained y (.Spread n t.span) n x.chain t.span) := by
      apply go.change
      intro s
      simp only [Parser.postfix_spread,h.toCursor.spreadEnd,h.toCursor.advance,bind_ok]
      simp [q,Machine.take,←show t = w.s.word p.index from rfl,attach,tight,cell]
    have full := made.invoked (fed := 0) (fee := amount e+2) h.live reach (by
      simp [beneath,bulk_cons,bulk_nil,amount];omega)
    have depth : x.chain.val = e.site.depth := by rw [←site];rfl
    rw [depth] at full
    exact full.map (fun _ _ _ g => suffixPaid h ne g (by decide))
  erw [ite_eq_right tight]
  obtain ⟨z,run,good⟩ := spreadRun a q.input trip.toAt
  let b := shifted a (runLength w.s a.index (nextStar w.s a.used))
  have reached : At w r m.tree b z := good
  have keep := Trip.fromReader trip.toLive good (shiftDone a _)
  have site := nodeExtent keep.toLive saved
  obtain ⟨o,problem,said'⟩ := reached.report (what := .DetachedSpread n) (d := .detached e.form)
    space (extent w.s e b.index) (fun _ hold => .detached (saved hold)) rfl
  obtain ⟨own,final⟩ := said'.own
  apply follows (readMarkers w a (nextStar w.s a.used))
  refine .done (go.keep h.live ?_) (.view (.view (.pass (.view (.pass (.value _ _))))))
    (suffixKept h base final ⟨(Ends.read w p).progress.trans (shiftDone a _).progress,
      le_rfl,?_,?_,rfl,rfl,rfl,rfl⟩ (adv.trans_le keep.forward))
  · intro s
    have cursor : Parser.postfix_spread_loop (Recovery.consumed m.input t) = .ok z := run
    have past : Parser.extent {m with input := z,stack := s} n = .ok (extent w.s e b.index) := by
      simpa only [Parser.extent,Machine.take,b] using site
    simp [Parser.postfix_spread,h.toCursor.spreadEnd,h.toCursor.advance,←show t = w.s.word p.index from rfl,
      attach,tight,cursor,past,problem,own]
  all_goals simp [shifted,a,advancePoint,Point.advance]

end

/-! The retired selection form reports the entire span of the operand it recovers. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {m y : Parser} {b : Point} {e : Term}

def colonItem (s : Source) (t : Token) (e x : Term) : Judgement Term := do
  issue .RetiredColon (across t.span (← preceding s).span)
  Grammar.chained s (.project e [x]) e e.site.depth t.span

theorem retired {x : Term} {n : raw.Node}
    (h : Live w r p m)
    (left : Saved r m.tree (.node n) (.term e)) (right : Ready r m x)
    (space : Space w p 2) (room : m.tree.bundles.val.length < Usize.max)
    (nodes : m.tree.nodes.val.length < Usize.max) (op : Usize) :
    Makes w r m p (fun y => Parser.retired y n op)
      (colonItem w.s (w.s.word op.val) e x) 3 (amount e+amount x+1) := by
  let t := w.s.word op.val
  let loc := across t.span (w.s.previous p.index).span
  let a := said p (Grammar.report .RetiredColon loc)
  obtain ⟨notes,error,ok⟩ := h.issue (by unfold Space at *;omega) .RetiredColon loc
  have trip := Trip.fromReader h ok
    ⟨le_rfl,le_rfl,by simp [said],by simp [said],rfl,rfl,rfl,rfl⟩
  obtain ⟨j,last,node⟩ := right.node
  obtain ⟨id,b,u,allocate,put,live,base,items,price,same⟩ := oneItem trip.toLive room node
  have prev := left.grow base.toExtends
  obtain ⟨v,get,site,read⟩ := Saved.cell prev
  have form : Saved r u (.form (.Select n id)) (.form (.project e [x])) :=
    fun _ hold => .project (prev hold) (items hold)
  have tail := formChain live (by rw [same]; exact nodes) (by simp [Space,said];unfold Space at space;omega)
    prev form v.chain t.span
  have depth : v.chain.val = e.site.depth := by rw [←site]; rfl
  rw [depth] at tail
  apply tail.before (p := p) (a := a)
    ⟨live,trip.toBase.trans base,le_rfl,le_rfl,rfl,rfl⟩ rfl
  · rw [price,billInput,billError]
  · simp [amount,beneath,terms,bulk_cons,bulk_nil];omega
  · intro s
    have readLast : Parser.last {m with stack := s,input := {m.input with notes := notes}} = .ok j := by
      simpa only [Parser.last] using last
    simp [Parser.retired,h.real.toAligned.token,h.before,←show t = w.s.page.word op.val from rfl,
      ←show loc = across t.span (w.s.previous p.index).span from rfl,error,readLast,allocate,put,get]
  intro out run
  exact .view (.view (.pass run))

theorem retiredOperand (k : Kind) :
    expression.retired_operand k = .ok (Layout.unary k && k != .Minus) := by
  cases k <;> simp [expression.retired_operand,Layout.unaryStart,Layout.unary,Layout.starts]

end

/-! Select one recovered atom after a colon or leave the next production untouched. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

theorem postfixColon {i : Nat} {n : raw.Node} (atoms : Atoms w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (last : Parser.last m = .ok n) (saved : Saved r m.tree (.node n) (.term e))
    (budget : Allows w m p xs (amount e+12))
    (go : w.s.canContinue p.index = true) (k : (w.s.word p.index).kind = .Colon) :
    Suffix w r m p xs e (colon w.s e) := by
  let t := w.s.word p.index
  let q := Machine.take m t
  let a := advancePoint w p
  have ne : t.kind ≠ .EndOfFile := by simp [t,k]
  have trip := fromWord h ne
  have adv : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  obtain ⟨j,strip,node⟩ := peel saved
  have cost : Paid m p q a (amount e+12) (amount e+120) := trip.incurs adv (by
    change bill m p+_ ≤ _;omega)
  have allow : Allows w q a xs (amount e+120) :=
    budget.after cost adv.le trip.limit (by omega)
  have size := budget.slots (k := 3) (by omega)
  have ready : ∀ s, Parser.last {m with stack := s} = .ok n := by
    intro s;simpa only [Parser.last] using last
  have stripped : ∀ s, Parser.strip_spreads {q with stack := s} n = .ok j :=
    fun s => strip {q with stack := s} rfl
  have le := underlying_le e
  have state : Live w r a q := trip.toLive
  unfold Suffix colon
  apply follows (eat w p)
  apply Runs.inspect
  dsimp only [join]
  by_cases first : (w.s.same a.index && Layout.unary (w.s.word a.index).kind &&
      (w.s.word a.index).kind != .Minus) = true
  · rw [ite_eq_left first]
    let rest := Action.Expr (.Retired j m.input.at) :: post :: xs
    have entry : Steps w.text m (post :: xs) q (.Expr .Primary :: rest) := by
      apply Steps.single h.live
      intro s stack
      obtain ⟨u,put,one⟩ := Machine.push stack post (by omega)
      obtain ⟨b,next,two⟩ := Machine.push one (.Expr (.Retired j m.input.at)) (by simp;omega)
      obtain ⟨z,top,three⟩ := Machine.push two (.Expr .Primary) (by simp;omega)
      refine ⟨z,three,?_⟩
      simp only [Bool.and_eq_true] at first
      have line : Reader.same_line (Recovery.consumed m.input t) = .ok true := by rw [←first.1.1];exact state.line
      have here : Reader.current (Recovery.consumed m.input t) = .ok (w.s.word a.index) := state.current
      dsimp only [q,t,Machine.take] at stripped line here ⊢
      simp at first
      simp [dispatch,Parser.parse_expression,Parser.postfix,h.current,k,h.follows,go,ready,
        Parser.expression,put,h.toCursor.advance,stripped,line,here,retiredOperand,first,next,top]
    apply Runs.earlier _ entry
    have grant : Allows w q a rest 30 := allow.small (by simp [rest];omega)
    apply (atoms (toNext lo adv) state grant).seq
    intro y b x got
    have reserve : Allows w y b xs (amount x+amount e+5) := by apply got.allow allow;omega
    have made := retired got.toLive (got.saved node) got.placed
      (reserve.space (by omega)) (reserve.bundles (by omega)) (reserve.nodes (by omega)) m.input.at
    have step : Applies w y (.Expr (.Retired j m.input.at)) (fun v => Parser.retired v j m.input.at) :=
      fun _ => rfl
    have result := made.returnTo (xs := post::xs) (fee := amount x+amount e+5)
      (fed := 0) got.toLive step (by omega)
    rw [h.clock] at result
    apply result.map
    intro z c y' made'
    apply suffixPaid h ne (fee := 100) _ (by decide)
    refine ⟨got.toTrip.trans made'.toTrip,made'.placed,?_⟩
    apply got.paid.trans made'.paid got.forward made'.forward
    simp [bonus];omega
  rw [ite_eq_right first]
  obtain ⟨notes,error,ok⟩ := state.issue (allow.space (by omega)) .RetiredColon t.span
  have placed := sealBase state node ok ⟨le_rfl,le_rfl,by simp [said],by simp [said],rfl,rfl,rfl,rfl⟩
  refine .done (Steps.single h.live ?_) (.view (.pass (.value _ _)))
    (suffixPaid h ne (fee := 1) (placed.weaker (by omega) le_rfl) (by decide))
  intro s stack
  obtain ⟨z,put,one⟩ := Machine.push stack post (by omega)
  refine ⟨z,one,?_⟩
  have line := state.line
  have here := state.current
  dsimp only [q,t,Machine.take] at stripped line here error ⊢
  simp at first
  simp [dispatch,Parser.parse_expression,Parser.postfix,h.current,k,h.follows,go,ready,
    Parser.expression,put,h.toCursor.advance,stripped,line,here,retiredOperand,error]
  grind

end

/-! The source continues with applications, selection, spread or member access at the exact postfix boundary. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {z : Reader}

variable {m : Parser} {xs : List Action} {e : Term}

set_option maxHeartbeats 2600000 in
theorem postfixRule {i : Nat} (rec' : Postfix w (i+1)) (args : Arguments w i)
    (later : Arguments w (i+1)) (select : Selector w i) (atoms : Atoms w (i+1)) :
    Postfix w i := by
  intro r p m xs e lo h node budget
  obtain ⟨n,last,saved⟩ := node.node
  have ready : ∀ s, Parser.last {m with stack := s} = .ok n := by
    intro s;simpa only [Parser.last] using last
  have space := budget.slots (k := 1) (by omega)
  apply Runs.child
  change Runs _ _ _ _ (postfixTerm w.s e) _ _
  unfold postfixTerm
  apply Runs.inspect
  dsimp only [join]
  cases go : w.s.canContinue p.index with
  | false =>
    exact postDone h node (fun s => by simp [Parser.postfix,h.follows,go])
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    cases k : (w.s.word p.index).kind <;>
      try exact postDone h node (fun s => by simp [Parser.postfix,h.follows,go,h.current,k,ready])
    case Star =>
      cases spread : w.s.spreads p.index p.used with
      | false =>
        exact postDone h node (fun s => by
          simp [Parser.postfix,h.follows,go,h.current,k,ready,Reader.spread,h.spreads,spread])
      | true =>
        have reach : Invokes w m post xs m (post::xs) (fun u => Parser.postfix_spread u n) := by
          apply postInvokes space;intro s t put
          simp [Parser.postfix,h.follows,go,h.current,k,ready,Reader.spread,h.spreads,spread,
            Parser.expression,put]
        exact repeatPost rec' lo budget
          (postfixSpread h node saved (budget.nodes (by omega)) (budget.space (by omega)) k reach)
    case LBracket =>
      by_cases mine : p.owned = some (w.s.word p.index).span.start
      · simp only [mine,ite_true]
        exact postDone h node (fun s => by
          simp [Parser.postfix,h.follows,go,h.current,k,ready,h.claimed,mine])
      simp only [ite_eq_right mine]
      have reach : Invokes w m post xs m (post::xs) (fun z => Parser.brackets z (some n)) := by
        apply postInvokes space;intro s t put
        simp [Parser.postfix,h.follows,go,h.current,k,ready,h.claimed,mine,Parser.expression,put]
      have whole := repeatPost rec' lo budget (select lo h saved budget k reach)
      rw [seqAssoc] at whole
      exact whole
    case Colon => exact repeatPost rec' lo budget (postfixColon atoms lo h last saved budget go k)
    case Dot =>
      have reach : Invokes w m post xs (Machine.take m (w.s.word p.index)) (post::xs)
          (fun z => Parser.dot z n (w.s.word p.index)) := by
        apply postInvokes space; intro s t put
        simp [Parser.postfix,h.follows,go,h.current,k,ready,Parser.expression,put,h.toCursor.advance,
          Machine.take]
      exact repeatPost rec' lo budget (postfixDot later lo h node saved budget k reach)
    case Tilde =>
      have reach : Invokes w m post xs m (post::xs) Parser.reject_grace := by
        apply postInvokes space;intro s t put
        simp [Parser.postfix,h.follows,go,h.current,k,ready,Parser.expression,put]
      have whole := repeatPost rec' lo budget (postfixGrace h node (budget.space (by omega)) k reach)
      simp only [seqAssoc] at whole
      exact whole
    all_goals
      obtain ⟨x,get,call⟩ := callable saved
      cases ok : canCall e with
      | false =>
        exact postDone h node (fun s => by
          simp [Parser.postfix,h.follows,go,h.current,k,ready,get,call,ok])
      | true =>
        have reach : Invokes w m post xs m (post::xs) (fun z => Parser.arguments z (.Call n)) := by
          apply postInvokes space;intro s t put
          simp [Parser.postfix,h.follows,go,h.current,k,ready,get,call,ok,Parser.expression,put]
        have whole := repeatPost rec' lo budget (postCall args lo h saved budget (by rw [k];rfl) reach)
        rw [seqAssoc] at whole
        exact whole

end

end RustM3.Driver
