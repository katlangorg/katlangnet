import Proofs.Driver.Comparisons
import Proofs.Driver.PatternValues

/-! Only the first link checks the left operand. Following links reuse the very same chain and include all prior depths. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m q y : Parser} {b : Point} {e : Term}

open Arena

variable {links : List Link} {c : Option raw.Chain} {n : raw.Node} {d : Usize} {right : Term}

/-- Suffix of the generated comparison frame after deciding whether
this is the first operator on this tier. -/
def addRight (op : Token) (first : raw.Node) (id : raw.Chain) (d : Usize)
    (m : Parser) : Result Parser := do
  let last ← Parser.last m
  let (rhs,q) ← Parser.operand m last .MisplacedSpread
  let t ← raw.Tree.link q.tree id op.kind rhs
  let e ← raw.Tree.expr t rhs
  let child ← expression.larger d e.chain
  let next ← Reader.current q.input
  let i ← layout.precedence next.kind
  if i = 5#usize then
    let more ← Reader.continues q.input
    if more then
      let (_,z) ← Reader.advance q.input
      let a ← Parser.expression {q with input := z,tree := t}
        (.Compare first (some id) child q.input.at)
      Parser.expression a (.Expression 6#usize)
    else Parser.chained {q with tree := t} (.Comparison first id) first child op.span
  else Parser.chained {q with tree := t} (.Comparison first id) first child op.span

structure FirstLink (w : SourceFile) (r : Mask) (m q : Parser) (p : Point) (e : Term)
    (links : List Link) (first : raw.Node) (id : raw.Chain) (d : Usize) : Prop where
  live : Live w (protect r (.links id)) p q
  origin : Base m q
  node : Saved (protect r (.links id)) q.tree (.node first) (.term e)
  depth : d.val = accumulated e links
  fresh : ¬existsAt m.tree (.links id)
  outside : ¬r (.links id)
  records : WrittenLinks (protect r (.links id)) q.tree id links

theorem includedLength {α} {a b : Vec α} (h : Includes a b) :
    a.val.length ≤ b.val.length := by
  by_contra! contra
  have pos := h (List.getElem?_eq_getElem (l := a.val) (i := b.val.length) contra)
  simp at pos

theorem firstLink (pending : PendingLinks w r m q p e links n c d) (got : Ready (openChain r c) q right)
    (space : Space w p) (room : q.tree.links.val.length < Usize.max) (idx : Usize) :
    ∃ a y x j id depth,
      (∀ s, Parser.comparison {q with stack := s} n c d idx =
        addRight (w.s.word idx.val) j id depth {y with stack := s}) ∧
      Read w (comparisonHead w.s e links) p a x ∧
      FirstLink w r m y a x links j id depth ∧ Ready (protect r (.links id)) y right ∧
      amount x ≤ amount e ∧ bill y a ≤ bill q p+2 ∧ a.index = p.index ∧ positionOf a = positionOf p ∧
      Ends p a := by
  obtain ⟨h,base,left,state⟩ := pending
  cases c with
  | some id =>
    obtain ⟨count,ne,fresh,free,get⟩ := state
    refine ⟨p,q,e,n,id,d,?_,?_,⟨h,base,left,count,fresh,free,get⟩,got,le_rfl,
      Nat.le_add_right _ _,rfl,rfl,Ends.refl _⟩
    · intro s
      simp [Parser.comparison,h.token,addRight]
    simp [comparisonHead,ne];exact .value _ _
  | none =>
    change links = [] at state
    subst links
    obtain ⟨j,a,z,step,derived,checked,node⟩ := checkOperand h left space
    have trip := Trip.fromReader h checked.toAt checked.ends
    let id := fresh q.tree.links
    let y := addEmpty {q with input := z} room
    obtain ⟨valid,extends',new,empty,price⟩ := openLinks trip.toLive room
    have free : ¬ r (.links id) := freshOutside h new
    have outside : ¬existsAt m.tree (.links id) := by
      have := includedLength base.links
      simpa [id,existsAt,index] using this
    obtain ⟨x,get,site,_⟩ := node.cell
    refine ⟨a,y,underlying e,j,id,x.chain,?_,derived,
      ⟨valid,base.trans (trip.toBase.trans extends'),?_,?_,outside,free,empty⟩,
      ?_,underlying_le _,?_,checked.index,checked.same,checked.ends⟩
    · intro s
      have look : raw.Tree.expr y.tree j = .ok x := get
      simp only [y,addEmpty] at look
      simp [Parser.comparison,h.token,step,chainEmpty _ room,y,addEmpty,look,addRight,id]
    · exact (node.openFresh new).grow extends'.toExtends
    · simp [accumulated,←site,location]
    · obtain ⟨idx,last,read⟩ := got
      exact ⟨idx,last,(read.openFresh new).grow extends'.toExtends⟩
    have used := checked.meter q
    change bill y a = bill q a+1 at price
    omega

end

/-! Append the right operand, update depth, and decide whether the next comparison is in the same chain. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {m q y : Parser} {xs : List Action} {e : Term}

variable {id : raw.Chain} {n : raw.Node} {d : Usize} {right : Term} {links : List Link}

def comparisonEnd (first : raw.Node) (id : raw.Chain) (d : Usize) (op : Token) (m : Parser) : Result Parser := do
  let next ← Reader.current m.input
  let i ← layout.precedence next.kind
  if i = 5#usize then
    let more ← Reader.continues m.input
    if more then
      let (_,z) ← Reader.advance m.input
      let a ← Parser.expression {m with input := z} (.Compare first (some id) d m.input.at)
      Parser.expression a (.Expression 6#usize)
    else Parser.chained m (.Comparison first id) first d op.span
  else Parser.chained m (.Comparison first id) first d op.span

theorem nextLink (h : FirstLink w r m q p e links n id d)
    (got : Ready (protect r (.links id)) q right)
    (space : Space w p) (room : linkAmount links < Usize.max) (op : Token) :
    let all := links ++ [(op.kind,underlying right)]
    ∃ a y child,
      (∀ s, addRight op n id d {q with stack := s} =
        comparisonEnd n id child op {y with stack := s}) ∧
      Read w (operand w.s right) p a (underlying right) ∧
      PendingLinks w r m y a e all n (some id) child ∧
      bill y a ≤ bill q p+1 ∧ a.index = p.index ∧ positionOf a = positionOf p ∧
      Ends p a := by
  obtain ⟨i,last,saved⟩ := got.node
  obtain ⟨j,a,z,step,derived,checked,node⟩ := checkOperand h.live saved space
  have trip := Trip.fromReader h.live checked.toAt checked.ends
  have base := h.origin.trans trip.toBase
  obtain ⟨t,put,valid,hold,big,stored,price,nodes⟩ :=
    extendLinks trip.toLive base h.fresh (.inr rfl) h.records room op.kind node
  have newNode := node.after hold
  obtain ⟨x,get,site,read⟩ := Saved.cell newNode
  obtain ⟨child,high,depth⟩ := maximum d x.chain
  refine ⟨a,_,child,?_,derived,
    ⟨valid,big,h.node.after hold,⟨?_,by simp,h.fresh,h.outside,stored⟩⟩,?_,
    checked.index,checked.same,checked.ends⟩
  · intro s
    have readLast : Parser.last {q with stack := s} = .ok i := by
      simpa only [Parser.last] using last
    simp [addRight,readLast,step,put,get,high,comparisonEnd]
  · simp [accumulated,depth,List.foldl_append,h.depth,←site,location]
  rw [price]
  exact checked.meter q

theorem chainSize (links : List Link) (op : Kind) (e x : Term) :
    chainWeight e (links ++ [(op,x)]) = chainWeight e links + amount x := by
  simp [chainWeight,linkAppend,Nat.add_assoc]

theorem compareMore (h : Cursor w p m.input) (next : choice w p) (op : Token)
    (size : xs.length+2 ≤ Usize.max) (s : Stack) (rest : Pending s xs) :
    ∃ t, Pending t (.Expr (.Expression 6#usize) :: .Expr (.Compare n (some id) d m.input.at) :: xs) ∧
      comparisonEnd n id d op {m with stack := s} =
        .ok {(Machine.take m (w.s.word p.index)) with stack := t} := by
  obtain ⟨u,put,one⟩ := Machine.push rest (.Expr (.Compare n (some id) d m.input.at)) (by omega)
  obtain ⟨t,push,two⟩ := Machine.push one (.Expr (.Expression 6#usize)) (by simp;omega)
  obtain ⟨k,get,eq⟩ := Layout.priorityValue (w.s.word p.index).kind
  exact ⟨t,two,by simp [comparisonEnd,h.current,get,eqval,eq,next.1,h.follows,next.2,
    h.advance,Parser.expression,put,push,Machine.take]⟩

theorem compareStop (h : Cursor w p m.input) (stop : ¬choice w p) (op : Token) :
    comparisonEnd n id d op m = Parser.chained m (.Comparison n id) n d op.span := by
  obtain ⟨k,get,eq⟩ := Layout.priorityValue (w.s.word p.index).kind
  simp [comparisonEnd,h.current,get,eqval,eq,h.follows]
  unfold choice at stop
  grind

end

/-! Completing a chain restores the original mask. Continuation consumes another real operator and never reuses a parenthesized chain. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {z : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

structure AssembledChain (w : SourceFile) (r : Mask) (m q : Parser) (a : Point) (size : Nat)
    (y : Parser) (b : Point) (e : Term) : Prop extends Trip w r m a y b where
  ready : Ready r y e
  cost : Paid q a y b (size+2) (amount e)

variable {id : raw.Chain} {n : raw.Node} {d : Usize} {links : List Link}

theorem completeChain {i : Nat} {start : Parser} {frame : Action} (rhs : Comparisons w i)
    (lo : i ≤ positionOf p)
    (state : PendingLinks w r m q p e links n (some id) d)
    (budget : Allows w q p ys (chainWeight e links+2))
    (op : Token) (live : start.input.stopped = false)
    (go : Invokes w start frame xs q ys (comparisonEnd n id d op)) :
    Runs w start p (frame :: xs) (comparisonTail w.s e links op) ys
      (AssembledChain w r m q p (chainWeight e links)) := by
  unfold comparisonTail
  apply Runs.inspect
  dsimp only [join]
  by_cases next : choice w p
  · rw [ite_eq_left next]
    have more := rhs lo state next.1 budget
    have size := budget.slots (k := 2) (by omega)
    refine (more.map ?_).earlier (go.step live (compareMore state.live.toCursor next op size))
    intro y b x g
    have pay := g.cost
    exact ⟨g.toTrip,g.ready,by unfold Paid at *;omega⟩
  rw [ite_eq_right next]
  obtain ⟨depth,_,_,fresh,read⟩ := state.partialChain
  have good : Live w r p q := state.live.close
  have form : Saved r q.tree (.form (.Comparison n id)) (.form (.comparison e links)) :=
    fun _ hold => .comparison (state.start.close hold) (read.seal fresh hold)
  have built := formChain good (budget.nodes (by omega)) (budget.space (by omega))
    state.start.close form d op.span
  have reach : Invokes w start frame xs q ys
      (fun z => Parser.chained z (.Comparison n id) n d op.span) := by
    apply go.change
    intro s
    exact compareStop (m := {q with stack := s}) good.toCursor next op
  have result := built.invoked (fed := 0) (fee := chainWeight e links+2) live reach (by
    simp [beneath,bulk_cons,chainWeight,linkAmount,amount];omega)
  rw [depth] at result
  refine result.map ?_
  intro y b x g
  have cost := g.paid
  exact ⟨⟨g.toLive,state.origin.trans g.toBase,g.progress,g.filled,g.opensBack,g.depthBack⟩,g.placed,
    by unfold Paid at *;omega⟩

end

/-! Assemble the comparison tier on a single chain. Each recursion consumes another comparison operator. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

set_option maxRecDepth 4096 in
theorem paidLink {fee size cost k : Nat}
    (used : Paid m p q a fee (size+k+530))
    (keep : positionOf b = positionOf a) (meter : bill y b ≤ bill q a + 3)
    (smaller : cost ≤ size+k) : Paid m p y b fee (cost+510) := by
  unfold Paid at used ⊢
  rw [keep];omega

theorem comparisonRule {i : Nat} (rhs : Expressions w (i+1)) (next : Comparisons w (i+1)) :
    Comparisons w i := by
  intro r m q p xs e links n c d lo state cmp budget
  let op := w.s.word p.index
  let size := chainWeight e links
  let a := advancePoint w p
  let y := Machine.take q op
  let frame := Action.Expr (.Compare n c d q.input.at)
  have notEOF : op.kind ≠ .EndOfFile := by
    change Layout.priority op.kind = 5 at cmp
    intro eq
    rw [eq] at cmp;contradiction
  have trip := fromWord state.live notEOF
  have adv : positionOf p < positionOf a := by
    unfold a;rw [progression notEOF];omega
  have fund : Paid q p y a (size+2) (size+600) := trip.incurs adv (by
    change bill q p + (size+600) ≤ _;omega)
  have allow : Allows w y a (frame :: xs) (size+100) :=
    budget.after fund trip.forward trip.limit (by simp [size];omega)
  have first := rhs 6#usize (toNext lo adv) trip.toLive
    (allow.small (ys := frame::xs) (by omega))
  apply Runs.child
  change Runs _ _ _ _ (comparisons w.s e links) _ _
  unfold comparisons
  apply follows (eat w p)
  apply first.seq
  intro u b x parsed
  have current := state.grow parsed.toLive (trip.toBase.trans parsed.toBase)
  have after : Allows w u b xs (size+amount x+20) := by
    apply parsed.allow allow
    simp;omega
  have pendingCost : Paid q p u b (size+2) (size+amount x+530) :=
    fund.trans parsed.paid trip.forward parsed.forward (by omega)
  have room : u.tree.links.val.length < Usize.max := by unfold Allows bill at after;omega
  have space : Space w b 2 := after.space (by omega)
  obtain ⟨p₁,z,l,j,id,k,one,derived,start,got,weight,leftBill,site,point,left⟩ :=
    firstLink current parsed.placed (after.space (by omega)) room q.input.at
  have nextSpace : Space w p₁ := by
    have := left.cost
    unfold Space at *;omega
  have rightRoom : linkAmount links < Usize.max := by
    unfold Allows at after;unfold size chainWeight at after;omega
  obtain ⟨p₂,v,depth,two,rightRead,stored,rightBill,site',point',right⟩ :=
    nextLink start got nextSpace rightRoom op
  let all := links ++ [(op.kind,underlying x)]
  have smaller : chainWeight l all ≤ size + amount x := by
    unfold all
    rw [chainSize]
    have := underlying_le x
    unfold size chainWeight;omega
  have keep : positionOf p₂ = positionOf b := point'.trans point
  have move : positionOf p < positionOf p₂ := by rw [keep];exact adv.trans_le parsed.forward
  have granted : Allows w v p₂ xs (chainWeight l all+2) := by
    unfold Allows at after ⊢
    rw [keep]
    omega
  have step : Invokes w u frame xs v xs (comparisonEnd j id depth op) := by
    intro s tail
    refine ⟨s,tail,?_⟩
    have act := one s
    rw [state.live.clock] at act
    exact act.trans (two s)
  apply follows derived
  apply follows rightRead
  have out := completeChain next (toNext lo move) stored granted op parsed.live step
  refine out.map ?_
  intro last b' value done
  have forward := trip.trans parsed.toTrip
  have over : p.index ≤ b'.index := by
    have := forward.progress
    have := done.progress
    omega
  refine ⟨⟨done.toLive,done.toBase,over,
    forward.filled.trans (left.filled.trans (right.filled.trans done.filled)),
    done.opensBack.trans (right.opens.trans (left.opens.trans forward.opensBack)),
    done.depthBack.trans (right.level.trans (left.level.trans forward.depthBack))⟩,
    done.ready,move.trans_le done.forward,?_⟩
  have before : Paid q p v p₂ (size+2) (chainWeight l all+510) :=
    paidLink pendingCost keep (by omega) smaller
  exact before.trans done.cost move.le done.forward (by unfold all;omega)

end

/-! The infix tier consumes exactly the operators above its binding threshold. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {m : Parser} {xs : List Action}

theorem seqAssoc {α β γ : Type} (x : Judgement α) (f : α → Judgement β) (g : β → Judgement γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  change join g (join f x) = join (fun a => join g (f a)) x
  induction x <;> simp [join, *]

theorem operatorStep {n : raw.Node} {k : Usize} (h : Live w r p m)
    (min : Usize) (last : Parser.last m = .ok n)
    (get : layout.precedence (w.s.word p.index).kind = .ok k)
    (eq : k.val = Layout.priority (w.s.word p.index).kind)
    (go : ¬(Layout.priority (w.s.word p.index).kind = 0 ∨
      Layout.priority (w.s.word p.index).kind < min.val ∨ w.s.canContinue p.index = false))
    (size : xs.length+3 ≤ Usize.max) :
    Steps w.text m (.Expr (.Operators min) :: xs) (Machine.take m (w.s.word p.index))
      (.Expr (.Expression (Layout.inc k)) ::
        .Expr (if Layout.priority (w.s.word p.index).kind = 5 then
          .Compare n none 0#usize m.input.at else .Binary n m.input.at) :: .Expr (.Operators min) :: xs) := by
  push Not at go
  apply Steps.single h.live
  intro s rest
  have ready : Parser.last {m with stack := s} = .ok n := by simpa only [Parser.last] using last
  obtain ⟨t,put,one⟩ := Machine.push rest (.Expr (.Operators min)) (by omega)
  obtain ⟨u,push,two⟩ := Machine.push one (.Expr (if Layout.priority (w.s.word p.index).kind = 5 then
      .Compare n none 0#usize m.input.at else .Binary n m.input.at)) (by simp;omega)
  obtain ⟨z,top,three⟩ := Machine.push two (.Expr (.Expression (Layout.inc k))) (by simp;omega)
  refine ⟨z,three,?_⟩
  have lt := Nat.not_lt_of_ge go.2.1
  unfold Layout.inc at top
  by_cases cmp : Layout.priority (w.s.word p.index).kind = 5 <;>
    simp only [cmp,↓reduceIte] at push lt <;>
    simp [dispatch,Parser.parse_expression,Parser.operators,h.current,get,
      eqval,UScalar.lt_equiv,eq,go,lt,h.follows,ready,h.toCursor.advance,
      Parser.expression,put,push,top,Machine.take,lift,cmp]

theorem operatorsRule {i : Nat} (rec' : Operators w (i+1)) (cmp : Comparisons w i)
    (rhs : Expressions w (i+1)) : Operators w i := by
  intro min r p m xs left lo h ready budget
  apply Runs.child
  change Runs _ _ _ _ (infixTail w.s min.val left) _ _
  unfold infixTail
  apply Runs.inspect
  dsimp only [join]
  by_cases stop : Layout.priority (w.s.word p.index).kind = 0 ∨
      Layout.priority (w.s.word p.index).kind < min.val ∨ w.s.canContinue p.index = false
  · rw [ite_eq_left stop]; exact .done (operatorsDone h min stop) (.value _ _) (steady h ready)
  rw [ite_eq_right stop]
  obtain ⟨n,last,saved⟩ := ready.node
  obtain ⟨k,get,eq⟩ := Layout.priorityValue (w.s.word p.index).kind
  have step := operatorStep h min last get eq stop (budget.slots (k := 3) (by omega))
  have small : k.val < Usize.max := by
    have low : Layout.priority (w.s.word p.index).kind ≤ 7 := by
      cases (w.s.word p.index).kind <;> decide
    have := platform;omega
  have right := (Layout.inc_val k small).trans (congrArg (· + 1) eq)
  have allow : Allows w m p (.Expr (.Operators min)::xs) (amount left+2) :=
    budget.small (by simp;omega)
  by_cases five : Layout.priority (w.s.word p.index).kind = 5
  · have eq6 : Layout.inc k = 6#usize := by rw [eqval];simp [right,five]
    rw [ite_eq_left five,eq6] at step
    rw [ite_eq_left five]
    have state : PendingLinks w r m m p left [] n none 0#usize :=
      ⟨h,Base.refl _,saved,rfl⟩
    apply again rec' lo budget
    have fund : Allows w m p (.Expr (.Operators min)::xs) (chainWeight left []+2) := by
      simpa [chainWeight,linkAmount,Grammar.chain,bulk_nil] using allow
    have started := ((cmp lo state five fund).map
      (target := Advanced w r m p (chainWeight left []+2) 500) (fun _ _ _ g => g.result)).earlier step
    simpa [chainWeight,linkAmount,Grammar.chain,bulk_nil] using started
  rw [ite_eq_right five] at step
  rw [ite_eq_right five]
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := fun k => stop (.inl (by rw [k];rfl))
  have first := binaryChild (rhs (Layout.inc k)) lo h saved allow le_rfl ne
  rw [right] at first
  have taken := (follows (eat w p) (f := fun _ => part (.expression (Layout.priority (w.s.word p.index).kind+1)) >>=
    combine w.s (w.s.word p.index) (w.s.word (p.index+1)) left) first).earlier step
  have full := again rec' lo budget taken
  rw [seqAssoc,seqAssoc] at full
  exact full

end

end RustM3.Driver
