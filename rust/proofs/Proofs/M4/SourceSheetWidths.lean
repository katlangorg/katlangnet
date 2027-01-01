import Proofs.Fragment.Complete
import Proofs.M4.ParserTrace
import Proofs.M4.SourceClauseJobs
import Proofs.M4.SourceOwnedComparisonDeclarations

/-! # Total width of M2 bundles and comparison lists

We count the entries in the entire raw arena, including scratch scopes.
In the M2 grammar an enclosure starts with two empty bundles. A completed
item is charged once, when its caller appends it. Closing a redundant
group copies the node, leaving the charged row in place. Calls in this
fragment use the argument bundle directly. There is no comparison step.

The connection to the Rust parser uses the same Charon and Aeneas
translation and library models as the M3 fragment proof. -/

namespace RustM4.Sheet.SourceSheetWidths

open Aeneas.Std katlang_kernel lexer RustM2 RustM3 RustM3.Fragment
open Layout parser Machine Recovery reader recovery

variable {p : Page} {m q y : Parser} {i j k l : Nat} {text : Text} {xs : List Action}
  {ts : List Tok} {arg : Bool} {e : syntax.Expression} {n : raw.Node} {u v : Span}


private def widths (a : raw.Tree) :=
  (a.bundles.val.map fun v => v.val.length).sum +
    (a.links.val.map fun v => v.val.length).sum

private theorem put_sum {vs : List (Vec raw.Node)} {old new : Vec raw.Node}
    (get : vs[i]? = some old) (size : new.val.length = old.val.length + 1) :
    ((vs.set i new).map fun v => v.val.length).sum =
      (vs.map fun v => v.val.length).sum + 1 := by
  induction vs generalizing i with
  | nil => simp at get
  | cons v vs ih =>
    cases i with
    | zero =>
      cases Option.some.inj get
      simp [size,Nat.add_right_comm]
    | succ i =>
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons,ih (i := i) get,Nat.add_assoc]

private theorem put_width {b : raw.Bundle} {v : Vec raw.Node}
    (get : m.tree.bundles.val[b.val]? = some v) (cap : v.val.length < Usize.max) (n : raw.Node) :
    widths (deposit m b (Arena.snoc v n cap)).tree = widths m.tree + 1 := by
  have size : (Arena.snoc v n cap).val.length = v.val.length + 1 := by simp [Arena.list]
  simp only [widths,deposit,write_val,put_sum get size,Nat.add_right_comm _ 1]

private theorem inside_width (m : Parser) (r : Reader) (room : Space m) :
    widths (inside m r false room).tree = widths m.tree := by
  simp [widths,inside,container,items,Arena.addBody,Arena.list]

/-- Only a trailing comma can change the notes during an expression.
In that case the fragment's placeholder step needs the preceding log. -/
private def Recorded (issue : Option Span) (notes : diagnostics.Notices) :=
  match issue with
  | none => True
  | some _ => ∃ ds, Retains notes ds 1000 ∧ ds.length < Usize.max

private def origin (issue : Option Span) (m : Parser) (notes : diagnostics.Notices) :=
  match issue with
  | none => m
  | some _ => notesAt m notes

private theorem at_origin {issue notes} (a : At p m i) : At p (origin issue m notes) i := by
  cases issue
  · exact a
  exact a.notes _

/-- A primary and its postfix operations leave one credit for the enclosing
row. The postcondition describes the returned node relative to the old arena. -/
private def Reads (p : Page) (ts : List Tok) (P : Nat → raw.Tree → raw.Node → Prop)
    (after : Kind → Prop := fun _ => True) (issue : Option Span := none) :=
  ∀ {i l} {m : Parser} {text : Text} {xs : List Action},
    Segment p i l ts → Fragment.Budget p m i ts.length xs → after (p.word (i + ts.length)).kind →
    Recorded issue m.input.notes →
    ∃ q n, Steps text m (.Expr .Primary :: .Expr .Postfix :: xs) q (.Expr .Postfix :: xs) ∧
      Trip (origin issue m q.input.notes) q (i + ts.length) ts.length ∧ q.result = some n ∧
      widths q.tree + 1 ≤ widths m.tree + ts.length ∧ P m.tree.bundles.val.length q.tree n

private def produces (arg : Bool) (e : syntax.Expression) (base : Nat)
    (t : raw.Tree) (n : raw.Node) := Produced t base arg n e

private theorem expression {P after issue} (read : Reads p ts P after issue)
    (seg : Segment p i l ts)
    (a : At p m i) (start : Lead (p.word i).kind) (pos : 0 < ts.length)
    (len : i + ts.length ≤ p.words.length)
    (fin : Machine.Boundary (p.word (i + ts.length)).kind)
    (fits : m.input.nesting.val + 2 * ts.length ≤ m.input.maximum.val)
    (storage : charge m + 4 * ts.length ≤ Usize.max)
    (space : xs.length + 8 * ts.length + 10 ≤ Usize.max)
    (next : after (p.word (i + ts.length)).kind) (history : Recorded issue m.input.notes) :
    ∃ q n, Steps text m (.Expr (.Expression 0#usize) :: xs) q xs ∧
      Trip (origin issue m q.input.notes) q (i + ts.length) ts.length ∧ q.result = some n ∧
      widths q.tree + 1 ≤ widths m.tree + ts.length ∧ P m.tree.bundles.val.length q.tree n := by
  have enter := primary (text := text) (xs := xs) a.clean.toAligned a.live 0#usize
    (by rw [a.clock]; exact start.plain.1) (by rw [a.clock]; exact start.plain.2.1)
    (by omega) (by omega)
  obtain ⟨raised,depth,restore⟩ := a.raised (by omega)
  have room : Fragment.Budget p (liftTwo m) i ts.length (tailFrames xs) := by
    refine ⟨raised,len,?_,?_,storage,by simp [tailFrames,operators]; omega⟩
    · have := (Machine.boundary _ fin).1
      intro tilde
      simp [postfixStart,tilde] at this
    rw [depth]
    change _ ≤ m.input.maximum.val + 2
    omega
  obtain ⟨q,n,step,path,last,cost,post⟩ := read (text := text) seg room next history
  have atEnd := (at_origin raised).travel path (Nat.le_add_right _ _) len
  have done := endItem (text := text) (xs := xs) atEnd.clean.toAligned atEnd.le atEnd.live
    last (by rw [atEnd.clock]; exact fin) 0#usize
  refine ⟨_,n,enter.trans (step.trans done),?_,last,cost,post⟩
  cases issue
  · exact path.lower restore
  have fit : (notesAt m q.input.notes).input.nesting.val + 2 ≤
      (notesAt m q.input.notes).input.maximum.val := by
    change m.input.nesting.val + 2 ≤ m.input.maximum.val
    omega
  exact Trip.lower (m := notesAt m q.input.notes) path ((a.notes _).raised fit).2.2

private theorem boolean (b : Bool) :
    Reads p [⟨.Boolean b,u⟩] (produces arg ⟨.Literal (.Boolean b),u⟩) := by
  intro i l m text xs seg room _ _
  obtain ⟨kind,site,_⟩ := shown seg.cons.1
  have atom : Atomic (p.word m.input.at.val) (.Boolean b) := by
    rw [room.clock]
    cases b
    · exact .no kind
    exact .yes kind
  have ne : (p.word i).kind ≠ .EndOfFile := by cases b <;> simp [kind,printed]
  have size := (enough (m := m) room.storage).2
  refine ⟨_,_,atomic room.clean.toAligned room.live room.toAt.silent atom size,
    room.toAt.leaf ne _ size,rfl,le_rfl,Produced.literal ?_⟩
  rw [←show (p.word m.input.at.val).span = u by rw [room.clock,site]]
  exact Arena.newest _ _ size

private theorem identifier_step (a : At p m i) (kind : (p.word i).kind = .Identifier)
    (site : (p.word i).span = u) (plain : (p.word (i+1)).kind ≠ .Tilde)
    (storage : charge m + 4 ≤ Usize.max) :
    ∃ q n, Steps text m (.Expr .Primary :: xs) q xs ∧ Trip m q (i+1) 1 ∧
      q.result = some n ∧ namedNode q.tree n u ∧ widths q.tree = widths m.tree := by
  have size := (enough storage).2
  refine ⟨_,_,identifier a.clean.toAligned a.live a.silent (by rw [a.clock,kind])
    (by rw [a.clock]; exact plain) size,a.leaf (by simp [kind]) _ size,rfl,?_,rfl⟩
  rw [←show (p.word m.input.at.val).span = u by rw [a.clock,site]]
  exact Arena.newest _ _ size

/-! ## Groups, calls and leaves -/

/-- The inside of a group is either empty or a single non-spread item.
Keep its private output even though the next step only uses the node. -/
private theorem group_rows {room : Space m}
    (content : (ts = [] ∧ e.term = .Literal .Empty) ∨
      (RustM2.Leaf arg ts e ∧ Reads p ts (produces arg e)))
    (seg : Segment p i l ts) (a : At p y i)
    (env : Enclosure m y room []) (g : Grows m y)
    (cl : (p.word (i + ts.length)).kind = .RParen)
    (len : i + ts.length ≤ p.words.length)
    (fits : y.input.nesting.val + 2 * ts.length ≤ y.input.maximum.val)
    (storage : charge y + 4 * ts.length ≤ Usize.max)
    (space : xs.length + 8 * ts.length + 12 ≤ Usize.max) (s : Span) :
    ∃ z, Steps text y (.Body (.Scope (localScope m .Parentheses)) :: xs) z xs ∧
      At p z (i + ts.length) ∧ Grows m z ∧ Distance y z ts.length ∧
      widths z.tree ≤ widths y.tree + ts.length ∧
      ∀ size : z.tree.nodes.val.length < Usize.max, ∃ node,
        raw.Tree.group z.tree (Arena.fresh m.tree.bodies) s =
          .ok (Arena.fresh z.tree.nodes,{z.tree with nodes := Arena.snoc z.tree.nodes node size}) ∧
        Produced {z.tree with nodes := Arena.snoc z.tree.nodes node size}
          m.tree.bundles.val.length arg (Arena.fresh z.tree.nodes) ⟨e.term,s⟩ := by
  rcases content with ⟨rfl,empty⟩ | ⟨leaf,read⟩
  · refine ⟨y,a.stopInner env cl false,a,g,⟨le_rfl,rfl⟩,le_rfl,fun size => ?_⟩
    rw [empty,Arena.noSlots env.scope env.opens rfl env.fields]
    exact ⟨_,Arena.emit _ _ _ _ size,.literal (Arena.newest _ _ size)⟩
  have enter := enterRow (xs := xs) (text := text) a env (lead leaf seg).start (by omega)
  obtain ⟨q,n,run,path,last,paid,row⟩ := expression (text := text)
    (after := fun _ => True) (issue := none)
    (xs := .Expr (.More (out m) .Many) :: localFrames m xs) read seg a (lead leaf seg)
    (leafLength leaf) len (by simp [cl,Machine.Boundary]) fits storage
    (by simp [localFrames]; omega) trivial trivial
  have atEnd := a.travel path (Nat.le_add_right _ _) len
  have ready := env.later path.toGrows
  obtain ⟨v,get,empty⟩ := ready.fields
  have cap : v.val.length < Usize.max := by rw [empty]; have := RustM2.room; simp; omega
  let w := Arena.snoc v n cap
  let z := deposit q (out m) w
  have put := putLast (text := text) (xs := localFrames m xs) atEnd.clean.toAligned
    atEnd.live last get cap .Many (by simp [atEnd.clock,cl]) (by simp [atEnd.clock,cl])
    (.inl (by simp [atEnd.clock,cl,starts]))
  have saved : Enclosure m z room [n] := by
    have := ready.deposit get w
    rwa [show w.val = [n] by simp [w,Arena.list,empty]] at this
  have pos := atEnd.deposit (out m) w
  refine ⟨z,enter.trans (run.trans (put.trans (pos.stopInner saved cl true))),pos,
    (g.trans path.toGrows).writeOut (Arena.index _).ge w,
    ⟨by rw [show charge z = charge q from depositCharge ..]; exact path.cost,path.returns⟩,
    (put_width get cap n).le.trans paid,?_⟩
  intro size
  have low := (List.getElem?_eq_some_iff.mp (env.fields.choose_spec.1)).choose
  have item := (Produced.put row (out m) low w).rebase g.bundles.larger
  obtain ⟨node,hit,regular,post⟩ := item.group s size
  exact ⟨_,Arena.redundant saved.scope saved.opens rfl saved.fields hit regular s size,post⟩

private theorem parentheses
    (content : (ts = [] ∧ e.term = .Literal .Empty) ∨
      (RustM2.Leaf arg ts e ∧ Reads p ts (produces arg e))) :
    Reads p (⟨.Open,u⟩ :: ts ++ [⟨.Close,v⟩]) (produces arg ⟨e.term,RustM2.extent u v⟩) := by
  intro i l m text xs seg b _ _
  rw [List.cons_append] at seg
  obtain ⟨op,left,_⟩ := shown seg.cons.1
  obtain ⟨middle,end'⟩ := seg.cons.2.append
  obtain ⟨cl,right,_⟩ := shown end'.cons.1
  change (p.word i).kind = .LParen at op
  change (p.word (i+1+ts.length)).kind = .RParen at cl
  have fits := b.fits
  have storage := b.storage
  have space := b.stack
  have len := b.end'
  simp only [List.length_append,List.length_cons,List.length_nil] at fits storage space len ⊢
  have fit : m.input.nesting.val + (2#usize).val ≤ m.input.maximum.val := by simp; omega
  obtain ⟨room,_⟩ := enough (m := m) (by omega)
  let r := opening m.input 2#usize
  let y := inside m r false room
  have a : At p y (i+1) := b.toAt.opened op _ fit (by decide) _
  obtain ⟨env,g,eq⟩ := enclosure m r room
  change charge y = _ at eq
  have enter := Machine.group (xs := .Expr .Postfix :: xs) (text := text)
    b.clean.toAligned b.live b.toAt.silent (by rw [b.clock,op]) room
    (by simp; omega) (b.toAt.begin op _ fit)
  let tail := Action.Expr (.Body .Group (Arena.fresh m.tree.bodies) m.input.at) ::
    .Expr .Postfix :: xs
  have deep : y.input.nesting.val + 2 * ts.length ≤ y.input.maximum.val := by
    change (under m.input 2#usize).nesting.val + 2 * ts.length ≤ m.input.maximum.val
    rw [(entered _ _ fit).2]
    simp
    omega
  obtain ⟨z,run,atZ,more,d,paid,grouped⟩ := group_rows (xs := tail) (text := text)
    content middle a env g cl (by omega) deep (by omega) (by simp [tail]; omega) (RustM2.extent u v)
  have cost := d.cost
  have spare : charge z < Usize.max := by omega
  have size : z.tree.nodes.val.length < Usize.max := by unfold charge at spare; omega
  obtain ⟨node,call,post⟩ := grouped size
  let back := {m.input with «at» := inc z.input.at}
  have close : Reader.finish z.input .Paren 2#usize = .ok back :=
    b.toAt.finish atZ _ fit (by decide) d.returns cl
  have same : back.tape = z.input.tape := by rw [d.returns]; rfl
  have span : RustM2.extent (p.word m.input.at.val).span
      (atZ.clean.toAligned.left back.at.val).span = RustM2.extent u v := by
    change RustM2.extent _ (atZ.clean.toAligned.left (inc z.input.at).val).span = _
    rw [b.clock,left,atZ.previous cl,right]
  conv at call => lhs; arg 3; rw [←span]
  have finish := finishGroup (xs := .Expr .Postfix :: xs) (text := text)
    atZ.clean.toAligned atZ.live _ _ close same call
  have kept := more.appendNode node size
  refine ⟨_,_,enter.trans (run.trans finish),⟨?_,?_,?_,rfl⟩,rfl,?_,post⟩
  · exact ⟨kept.nodes,kept.bundles,kept.bodies,kept.tables,kept.links,kept.patterns,
      kept.groups,kept.families,kept.holes,kept.assignments,kept.numbers⟩
  · have cost' : charge z ≤ (charge m + 4 + 4 * ts.length : Nat) := by omega
    simp [charge,origin,Arena.list] at cost' ⊢
    omega
  · change (inc z.input.at).val = _
    rw [(atZ.next (by simp [cl])).2]
    omega
  change widths z.tree + 1 ≤ _
  rw [show widths y.tree = widths m.tree from inside_width ..] at paid
  omega

/-- The same call step handles a nested nullary leaf and the worksheet's
last row. Its saved output can survive the closing step without a copy. -/
private def CallRows (p : Page) (ts : List Tok) (args : List syntax.Argument)
    (issue : Option Span) :=
  ∀ {i l} {m y : Parser} {room : Space m} {text : Text} {xs : List Action},
    Segment p i l ts → At p y i → Enclosure m y room [] → Grows m y →
    (p.word (i + ts.length)).kind = .RParen →
    0 < y.input.owed.paren.val → Recorded issue y.input.notes →
    y.input.nesting.val + 2 * ts.length ≤ y.input.maximum.val →
    charge y + 4 * ts.length ≤ Usize.max → xs.length + 8 * ts.length + 12 ≤ Usize.max →
    ∃ z, Steps text y (.Body (.Scope (localScope m .Parentheses)) :: xs) z xs ∧
      At p z (i + ts.length) ∧ Grows m z ∧ Distance (notesAt y z.input.notes) z ts.length ∧
      (issue = none → z.input.notes = y.input.notes) ∧
      widths z.tree ≤ widths y.tree + ts.length ∧
      ∃ ns, Enclosure m z room ns ∧ (args = [] → ns = [])

private theorem no_args : CallRows p [] [] none := by
  intro i l m y room text xs _ a env g cl _ _ _ _ _
  exact ⟨y,a.stopInner env cl false,a,g,⟨le_rfl,rfl⟩,fun _ => rfl,le_rfl,[],env,fun _ => rfl⟩

private def call_output (s v : Span) (args : List syntax.Argument)
    (base : Nat) (t : raw.Tree) (n : raw.Node) :=
  args = [] → Produced t base true n ⟨.Nullary s,RustM2.extent s v⟩

private theorem call_rows {s : Span} {args issue} (read : CallRows p ts args issue) :
    Reads p (invocation s u ts v) (call_output s v args) (issue := issue) := by
  intro i l m text xs seg b _ history
  simp only [invocation,List.cons_append,List.nil_append] at seg
  obtain ⟨kind,id,line⟩ := shown seg.cons.1
  obtain ⟨op,_,same⟩ := shown seg.cons.2.cons.1
  obtain ⟨middle,end'⟩ := seg.cons.2.cons.2.append
  obtain ⟨cl,right,_⟩ := shown end'.cons.1
  change (p.word (i+1)).kind = .LParen at op
  change (p.word (i+1+1+ts.length)).kind = .RParen at cl
  have storage := b.storage
  have space := b.stack
  have fits := b.fits
  have len := b.end'
  simp only [invocation,List.length_append,List.length_cons,List.length_nil]
    at storage space fits len ⊢
  obtain ⟨q,n,first,path,last,node,unchanged⟩ := identifier_step (text := text)
    (xs := .Expr .Postfix :: xs) b.toAt kind id (by simp [op]) (by omega)
  have a := b.toAt.travel path (by omega) (by omega)
  have fit : q.input.nesting.val + (1#usize).val ≤ q.input.maximum.val := by
    rw [path.returns]; simp; omega
  have used := path.cost
  obtain ⟨room,_⟩ := enough (m := q) (by omega)
  have enter := a.call (xs := xs) (text := text) op (by simp [same,line])
    room (by omega) fit last node
  let r := opening q.input 1#usize
  let y := inside q r false room
  have atY : At p y (i+1+1) := a.opened op _ fit (by decide) _
  obtain ⟨env,g,eq⟩ := enclosure q r room
  change charge y = _ at eq
  let tail := Action.Expr (.Body (.Arguments (.Call n)) (Arena.fresh q.tree.bodies)
    q.input.at) :: .Expr .Postfix :: xs
  have deep : y.input.nesting.val + 2 * ts.length ≤ y.input.maximum.val := by
    change (under q.input 1#usize).nesting.val + 2 * ts.length ≤ q.input.maximum.val
    rw [(entered _ _ fit).2,path.returns]
    simp
    omega
  obtain ⟨w,run,atW,grown,d,quiet,paid,ns,saved,empty⟩ := read (xs := tail) (text := text)
    middle atY env g cl (a.owe fit)
    (by change Recorded issue q.input.notes; rw [path.returns]; exact history)
    deep (by omega) (by simp [tail]; omega)
  have cost : charge w ≤ charge y + 4 * ts.length := d.cost
  have size := (enough (m := w) (by omega)).2
  have hit : namedNode w.tree n s := grown.nodes _ _ node
  have room' : Space (notesAt q w.input.notes) := ⟨room.bundles,room.scope,room.table⟩
  have saved' : Enclosure (notesAt q w.input.notes) w room' ns :=
    ⟨saved.scope,saved.table,saved.opens,saved.fields⟩
  have close := (a.notes w.input.notes).endingCall (text := text) (xs := .Expr .Postfix :: xs)
    atW fit d.returns cl saved' hit size
  rw [right] at close
  let back := {q.input with «at» := inc w.input.at, notes := w.input.notes}
  let f := raw.Form.Call n (out q)
  let z := yieldAt {w with input := back} f (RustM2.extent s v) (inc 0#usize) size
  obtain ⟨more,price⟩ := At.node {w with input := back} f (RustM2.extent s v) (inc 0#usize) size
  refine ⟨z,Arena.fresh w.tree.nodes,first.trans (enter.trans (run.trans close)),
    ⟨?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · have g' : Grows m z := (path.toGrows.trans (grown.reader back)).trans more
    cases issue
    · exact g'
    exact g'.replace _ z.input
  · change charge z = charge w + 1 at price
    have old : charge (origin issue m z.input.notes) = charge m := by cases issue <;> rfl
    rw [old]
    omega
  · change (inc w.input.at).val = _
    rw [(atW.next (by simp [cl])).2]
    omega
  · change back = {(origin issue m w.input.notes).input with «at» := inc w.input.at}
    unfold back
    cases issue
    · have kept : w.input.notes = q.input.notes := quiet rfl
      rw [kept,path.returns]
      rfl
    rw [path.returns]
    rfl
  · change widths w.tree + 1 ≤ _
    rw [show widths y.tree = widths q.tree from inside_width ..,unchanged] at paid
    omega
  intro nil
  have low := (List.getElem?_eq_some_iff.mp hit).choose
  exact Produced.nullary (Arena.newest _ _ size) ⟨_,Arena.earlier hit _ size⟩
    (by rw [empty nil] at saved; exact saved.fields)
    (low.trans_eq (Arena.index _).symm) (path.bundles.larger.trans (Arena.index _).ge)

private theorem leaves (leaf : RustM2.Leaf arg ts e) : Reads p ts (produces arg e) := by
  induction leaf with
  | boolean => exact boolean _
  | @empty _ left _ =>
    exact parentheses (ts := []) (e := ⟨.Literal .Empty,left⟩) (.inl ⟨rfl,rfl⟩)
  | parameter =>
    intro i l m text xs seg b _ _
    obtain ⟨kind,site,_⟩ := shown seg.cons.1
    obtain ⟨q,n,run,path,last,hit,same⟩ := identifier_step (text := text)
      (xs := .Expr .Postfix :: xs) b.toAt kind site b.plain b.storage
    exact ⟨q,n,run,path,last,by rw [same]; exact le_rfl,Produced.refer hit⟩
  | @call s u v =>
    intro i l m text xs seg b _ _
    obtain ⟨q,n,run,path,last,cost,post⟩ := call_rows (s := s) (u := u) (v := v)
      (text := text) no_args seg b trivial trivial
    exact ⟨q,n,run,path,last,cost,post rfl⟩
  | group child ih => exact parentheses (.inr ⟨child,ih⟩)

/-! ## Arguments and trailing comma recovery -/

private def describes (actual : syntax.Argument) (base : Nat) (t : raw.Tree) (n : raw.Node) :=
  ∀ out : raw.Bundle, out.val < base → Secure t out n actual

/-- A postfix star emits a node. The argument still occupies one slot. -/
private theorem argument {actual} (written : RustM2.Argument ts actual) :
    Reads p ts (describes actual) Separator := by
  intro i l m text xs seg b fin _
  cases written with
  | one leaf =>
    obtain ⟨q,n,step,d,last,paid,row⟩ := leaves leaf (text := text) seg b trivial trivial
    exact ⟨q,n,step,d,last,paid,fun _ low _ g => .one (Produced.retained row g low)⟩
  | @spread ts e marker leaf attached =>
    obtain ⟨part,rest⟩ := seg.append
    obtain ⟨star,here,_⟩ := shown rest.cons.1
    change (p.word (i+ts.length)).kind = .Star at star
    have touch : (p.word (i+ts.length-1)).span.end = (p.word (i+ts.length)).span.start := by
      rw [(writtenEnd leaf part).1,here,attached]
    obtain ⟨a,len,_,fits,storage,space⟩ := b
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,←Nat.add_assoc]
      at len fin ⊢
    simp only [List.length_append,List.length_cons,List.length_nil] at fits storage space
    have room : Fragment.Budget p m i ts.length xs :=
      ⟨a,by omega,by simp [star],by omega,by omega,by omega⟩
    obtain ⟨q,n,step,d,last,paid,row⟩ := leaves leaf (text := text) part room trivial trivial
    dsimp only [origin] at d
    have end' := a.travel d (Nat.le_add_right _ _) (by omega)
    obtain ⟨item,hit,span,small⟩ := Produced.argument row
    obtain ⟨adjacent,cont,role⟩ := end'.star star fin touch
    have size := (enough (m := q) (by have := d.cost; omega)).2
    have post := Machine.spread (text := text) (xs := xs) end'.clean.toAligned end'.live
      (by omega) last hit span small size (by rw [end'.clock,star]) adjacent cont role
    let token := p.word q.input.at.val
    let f := raw.Form.Spread n token.span
    let z := yieldAt (Machine.take q token) f (RustM2.extent e.span token.span)
      (inc item.chain) size
    obtain ⟨more,cost⟩ := At.node (Machine.take q token) f (RustM2.extent e.span token.span)
      (inc item.chain) size
    have g : Grows q z := ((Grows.refl q).reader _).trans more
    have ne : (p.word (i+ts.length)).kind ≠ .EndOfFile := by simp [star]
    have path : Trip q z (i+ts.length+1) 1 := by
      refine ⟨g,?_,?_,?_⟩
      · change charge z = charge q + 1 at cost
        omega
      · simp only [z,yieldAt,Machine.take,token,end'.advance ne]
        exact (end'.next ne).2
      simp only [z,yieldAt,Machine.take,token,end'.advance ne]
    refine ⟨z,Arena.fresh q.tree.nodes,step.trans post,d.trans path,rfl,
      Nat.le_succ_of_le paid,fun out low t keep => ?_⟩
    have written : z.tree.nodes.val[(Arena.fresh q.tree.nodes).val]? =
        some ⟨f,some (RustM2.extent e.span token.span),some (RustM2.extent e.span token.span),
          inc item.chain⟩ := Arena.newest _ _ size
    exact .spread (Produced.retained row ((g.retain out).trans keep) low)
      ⟨_,keep.nodes _ _ written⟩

section
variable {room : Space m} {past args : List syntax.Argument}

/-- Commit one argument. Both the comma and the closing delimiter write
the item before transferring control. -/
private theorem serve_one {u} (h : Course p m room q i past)
    (written : RustM2.Argument ts u) (seg : Segment p i l ts)
    (c : Cut) (fin : (p.word (i+ts.length)).kind = c.kind)
    (len : i+ts.length ≤ p.words.length)
    (fits : q.input.nesting.val + 2 * ts.length ≤ q.input.maximum.val)
    (storage : charge q + 4 * ts.length ≤ Usize.max)
    (space : xs.length + 8 * ts.length + 11 ≤ Usize.max) :
    ∃ z, Steps text q (.Expr (.List (out m) .Many) :: xs) z (c.after m xs) ∧
      Course p m room z (i+ts.length+c.extra) (past++[u]) ∧ Distance q z ts.length ∧
      widths z.tree ≤ widths q.tree + ts.length := by
  have begin := rows (xs := xs) (text := text) h.live (out m) .Many (by omega)
  have sep : Separator (p.word (i+ts.length)).kind := by rw [fin]; exact c.separator
  obtain ⟨y,n,parse,path,last,paid,item⟩ := expression (text := text) (issue := none)
    (xs := .Expr (.More (out m) .Many) :: xs) (argument written) seg h.toAt
    (firstArg written seg) (fullArg written) len sep.finish fits storage
    (by simp; omega) sep trivial
  dsimp only [origin] at path
  obtain ⟨v,cap,get,all⟩ := h.build path len (fullArg written) (item _ h.earlier)
  let z := deposit y (out m) (Arena.snoc v n cap)
  have a := h.toAt.travel path (Nat.le_add_right _ _) len
  have cost : charge z ≤ charge q + 4 * ts.length :=
    (depositCharge y _ _).le.trans path.cost
  have bound : widths z.tree ≤ widths q.tree + ts.length := (put_width get cap n).le.trans paid
  cases c with
  | close =>
    have cl : (p.word y.input.at.val).kind = .RParen := by rw [a.clock,fin]; rfl
    have post := putLast (text := text) (xs := xs) a.clean.toAligned a.live last get cap .Many
      (by simp [cl]) (by simp [cl]) (.inl (by simp [cl,starts]))
    exact ⟨z,begin.trans (parse.trans post),all,⟨cost,path.returns⟩,bound⟩
  | comma =>
    have mark : (p.word (i+ts.length)).kind = .Comma := fin
    have post := Machine.comma (text := text) (xs := xs) a.clean.toAligned a.live last get cap
      .Many (by omega) (by rw [a.clock,mark]) (a.comma mark)
    have ne : (p.word (i+ts.length)).kind ≠ .EndOfFile := by simp [mark]
    refine ⟨_,begin.trans (parse.trans post),all.consume ne,⟨cost,?_⟩,bound⟩
    change consumed y.input (p.word y.input.at.val) =
      {q.input with «at» := (consumed y.input (p.word y.input.at.val)).at}
    rw [a.advance ne,path.returns]

private theorem serve_list (h : Course p m room q i past) (terms : Sep RustM2.Argument ts args)
    (seg : Segment p i l ts) (c : Cut) (fin : (p.word (i+ts.length)).kind = c.kind)
    (len : i+ts.length ≤ p.words.length)
    (fits : q.input.nesting.val + 2 * ts.length ≤ q.input.maximum.val)
    (storage : charge q + 4 * ts.length ≤ Usize.max)
    (space : xs.length + 8 * ts.length + 11 ≤ Usize.max) :
    ∃ z, Steps text q (.Expr (.List (out m) .Many) :: xs) z (c.after m xs) ∧
      Course p m room z (i+ts.length+c.extra) (past++args) ∧ Distance q z ts.length ∧
      widths z.tree ≤ widths q.tree + ts.length := by
  induction terms generalizing q i past with
  | one arg => exact serve_one h arg seg c fin len fits storage space
  | @more left a sep right args arg _ ih =>
    obtain ⟨part,rest⟩ := seg.append
    obtain ⟨mark,remaining⟩ := rest.cons
    simp only [List.length_append,List.length_cons] at fin len fits storage space ⊢
    obtain ⟨y,one,cursor,d,paid⟩ := serve_one (text := text) (xs := xs) h arg part .comma
      (shown mark).1 (by omega) (by omega) (by omega) (by omega)
    simp only [Cut.extra] at cursor
    have eq : i+left.length+1+right.length = i+(left.length+(right.length+1)) := by omega
    obtain ⟨z,tail,result,cost,bound⟩ := ih cursor remaining (by rw [eq]; exact fin)
      (by omega) (by rw [d.returns]; dsimp only; omega) (by have := d.cost; omega) (by omega)
    simp only [eq,List.append_assoc,List.singleton_append] at result
    exact ⟨z,one.trans tail,result,⟨by have := (d.trans cost).cost; omega,
      (d.trans cost).returns⟩,by omega⟩

/-- A missing final argument does not advance the cursor. The preceding
comma pays for its placeholder, including the write to the output. -/
private theorem placeholder (h : Course p m room q i args)
    (cl : (p.word i).kind = .RParen) (comma : (p.word (i-1)).kind = .Comma)
    (owed : 0 < q.input.owed.paren.val) (history : Recorded (some v) q.input.notes)
    (size : charge q + 4 ≤ Usize.max) (fit : q.input.nesting.val + 2 ≤ q.input.maximum.val)
    (space : xs.length + 8 ≤ Usize.max) :
    ∃ z, Steps text q (.Expr (.List (out m) .Many) :: localFrames m xs) z xs ∧
      At p z i ∧ Grows m z ∧ charge z = charge q + 1 ∧
      z.input = {q.input with notes := z.input.notes} ∧ widths z.tree = widths q.tree + 1 ∧
      ∃ ns, Enclosure m z room ns := by
  obtain ⟨ds,kept,bound⟩ := history
  let s := (p.word i).span
  have cap := (enough size).2
  have start := rows (xs := localFrames m xs) (text := text) h.live (out m) .Many
    (by simp [localFrames]; omega)
  obtain ⟨bag,_,missing⟩ := missingExpression (text := text)
    (xs := .Expr (.More (out m) .Many) :: localFrames m xs) h.toAt cl comma owed kept bound
    cap fit (by simp [localFrames]; omega)
  let y := yieldAt (notesAt q bag) .Placeholder s 0#usize cap
  let n := Arena.fresh q.tree.nodes
  have a : At p y i := (h.toAt.notes bag).yielded _ _ _ _
  obtain ⟨ns,env,count,_⟩ := h.kept
  obtain ⟨w,get,fields⟩ := env.fields
  have fits : w.val.length < Usize.max := by
    rw [fields]; have := h.bound; have := h.range; have := RustM2.room; omega
  let u := Arena.snoc w n fits
  have atZ := a.deposit (out m) u
  obtain ⟨step,cost⟩ := At.node (notesAt q bag) .Placeholder s 0#usize cap
  have g : Grows q y := ((Grows.refl q).reader _).trans step
  have saved := (env.later g).deposit get u
  have put := putLast (text := text) (xs := localFrames m xs) (m := y) (n := n)
    (out := out m) a.clean.toAligned a.live rfl get fits .Many
    (by simp [a.clock,cl]) (by simp [a.clock,cl]) (.inl (by simp [a.clock,cl,starts]))
  have close := atZ.stopInner (text := text) (xs := xs) saved cl true
  exact ⟨_,start.trans (missing.trans (put.trans close)),atZ,
    (h.toGrows.trans g).writeOut (Arena.index _).ge u,(depositCharge _ _ _).trans cost,
    rfl,put_width (m := y) (b := out m) get fits n,_,saved⟩

private theorem argument_rows {issue} (range : p.words.length ≤ 4096)
    (items : Args v ts args issue) :
    CallRows p ts args issue := by
  cases items with
  | nil => exact no_args
  | some terms =>
    intro i l m y room text xs seg a env g cl _ _ fits storage space
    have len : i+ts.length < p.words.length := lt_of_not_ge (mt (p.final _).mpr (by simp [cl]))
    have enter := enterList (text := text) (xs := xs) a env (firstInList terms seg) (by omega)
    obtain ⟨z,run,final,d,paid⟩ := serve_list (text := text) (xs := localFrames m xs)
      (Course.start a env g range) terms seg .close cl len.le fits storage
      (by simp [localFrames]; omega)
    simp only [Cut.extra,Nat.add_zero,List.nil_append] at final
    obtain ⟨ns,saved,_,_⟩ := final.kept
    have close := final.toAt.stopInner (text := text) (xs := xs) saved cl true
    refine ⟨z,enter.trans (run.trans close),final.toAt,final.toGrows,⟨d.cost,?_⟩,?_,paid,ns,saved,
      fun nil => by subst args; cases terms⟩
    · rw [d.returns]
      rfl
    intro _
    rw [d.returns]
  | @trailing ts args _ terms =>
    intro i l m y room text xs seg a env g cl owed history fits storage space
    obtain ⟨part,end'⟩ := seg.append
    have sep : (p.word (i+ts.length)).kind = .Comma := (shown end'.cons.1).1
    have enter := enterList (text := text) (xs := xs) a env (firstInList terms part) (by omega)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,←Nat.add_assoc]
      at cl fits storage space ⊢
    have len : i+ts.length+1 < p.words.length := lt_of_not_ge (mt (p.final _).mpr (by simp [cl]))
    obtain ⟨w,run,final,d,paid⟩ := serve_list (text := text) (xs := localFrames m xs)
      (Course.start a env g range) terms part .comma sep (by omega) (by omega) (by omega)
      (by simp [localFrames]; omega)
    simp only [Cut.extra,List.nil_append] at final
    obtain ⟨z,finish,atZ,more,cost,back,price,ns,saved⟩ := placeholder (text := text) (xs := xs)
      (v := v) final cl (by rwa [Nat.add_sub_cancel]) (by rw [d.returns]; exact owed)
      (by rw [d.returns]; exact history) (by have := d.cost; omega)
      (by rw [d.returns]; dsimp only; omega) (by omega)
    refine ⟨z,enter.trans (run.trans finish),atZ,more,⟨?_,?_⟩,nofun,by omega,ns,saved,
      fun nil => by subst args; cases terms⟩
    · change charge z ≤ charge y + _
      have := d.cost
      omega
    rw [back,d.returns]
    rfl

end

/-! ## Declaration head and body -/

open parser.declarations parser.declarations.groups diagnostics

variable {ps : List syntax.Parameter} {b : raw.Bundle} {facts : signatures.Facts}
  {c : layout.Index} {r : Reader}

/-- The checked head accounts for all five charged records. Three are
distinct empty bundles. The separate comparison table is framed by the
head action, starting from the root tree. -/
private theorem checked_width {start} (h : Header p m ps i)
    (step : groups.Parser.finish_head m text start = .ok q) (ok : Checked q ps b) :
    widths q.tree = 0 := by
  have same :=
    (SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison.finish_head
      q step).links
  have blank : q.tree.links.val = [] := by
    change q.tree.links = m.tree.links at same
    rw [same,h.tree]
    rfl
  have cost := ok.cost
  unfold charge at cost
  have count := ok.free.size
  have body := (List.getElem?_eq_some_iff.mp ok.parent.scope).choose
  have size : q.tree.bundles.val.length ≤ 3 := by omega
  have out0 : baseBody.output.val = 0 := rfl
  have open1 : baseBody.opens.val = 1 := rfl
  have ne := ok.distinct
  have low := (List.getElem?_eq_some_iff.mp ok.fields.choose_spec.1).choose
  simp only [widths,blank,List.map_nil,List.sum_nil,Nat.add_zero]
  apply List.sum_eq_zero
  intro k mem
  obtain ⟨v,atV,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp atV
  have inside := (List.getElem?_eq_some_iff.mp get).choose
  have empty : ∃ w, q.tree.bundles.val[j]? = some w ∧ w.val = [] := by
    have pos : j = baseBody.output.val ∨ j = baseBody.opens.val ∨ j = b.val := by omega
    rcases pos with rfl | rfl | rfl
    · exact ok.parent.fields
    · exact ok.parent.opens
    exact ok.fields
  obtain ⟨w,hit,nil⟩ := empty
  rw [Option.some.inj (get.symm.trans hit),nil,List.length_nil]

/-- Filing a clause only changes the group table after allocating its
output body. This leaf cannot be a block, so the sole extra bundle is the
new body's empty open list. -/
private theorem filed_width {d : Declarations} {t : raw.Tree}
    (stored : ClauseRow m ps b n e) (room : charge m < Usize.max)
    (step : groups.Parser.finish_clause m (pendingFor r ps c facts b) =
      .ok {m with tree := t,declarations := d}) : widths t = widths m.tree := by
  obtain ⟨id,w,output,frame,_⟩ := SourceAdmission.source_clause_jobs step
  unfold charge at room
  have add := stored.expr.plain stored.fields (by omega) (by omega)
  cases Result.ok_injective (output.symm.trans add)
  change t = _ at frame
  rw [frame]
  simp [widths,Arena.addBody,Arena.list]

private theorem body_row (a : At p m i)
    (wait : Machine.Pending m.stack (clauseStack (pendingFor r ps c facts b)))
    (checked : Checked m ps b) (ok : facts.ordinary = true)
    (leaf : RustM2.Leaf false ts e) (seg : Segment p i l ts)
    (next : (p.word (i+ts.length)).kind = .Identifier)
    (later : (p.word (i+ts.length)).line.val ≠ (p.word (i+ts.length-1)).line.val)
    (len : i+ts.length ≤ p.words.length) (size : p.words.length ≤ 4096)
    (flat : m.input.nesting.val = 0) (depth : m.input.maximum.val = 8192) :
    ∃ z, Parser.drive m text = Parser.drive z text ∧ Machine.Pending z.stack [returnRoot] ∧
      At p z (i+ts.length) ∧ z.input = {m.input with «at» := z.input.at} ∧
      charge z ≤ 7 + 4 * ts.length ∧ FiledRow z ps e (p.word 0).span ∧
      widths z.tree ≤ widths m.tree + ts.length := by
  let pending := pendingFor r ps c facts b
  let tail := [Action.Body (.Clause pending),returnRoot]
  have huge := RustM2.room
  have init := rows (text := text) (xs := tail) a.live b .One (by simp [tail]; omega)
  obtain ⟨q,n,read,path,last,paid,row⟩ := expression (text := text)
    (after := fun _ => True) (issue := none)
    (xs := .Expr (.More b .One) :: tail) (leaves leaf) seg a (lead leaf seg)
    (leafLength leaf) len (by simp [Machine.Boundary,next]) (by omega)
    (by rw [checked.cost]; omega) (by simp [tail]; omega) trivial trivial
  dsimp only [origin] at path
  have atNext := a.travel path (Nat.le_add_right _ _) len
  obtain ⟨v,get,empty⟩ := checked.fields
  have site := path.bundles _ _ get
  have cap : v.val.length < Usize.max := by rw [empty]; simp; omega
  have put := putLast (text := text) (xs := tail) (out := b) atNext.clean.toAligned
    atNext.live last site cap .One (by simp [atNext.clock,next]) (by simp [atNext.clock,next])
    (.inr ⟨rfl,by rw [atNext.clean.left,atNext.clock]; exact later⟩)
  let new := Arena.snoc v n cap
  let z := deposit q b new
  obtain ⟨s,ready,drive⟩ := init.trans (read.trans put) _ wait
  obtain ⟨u,left,link⟩ := nextFrame (m := {z with stack := s}) text atNext.live ready
  let w := {z with stack := u}
  have pos : At p w (i+ts.length) :=
    ⟨atNext.clean,atNext.clock,atNext.bound,atNext.live,atNext.fill,atNext.nested,atNext.quiet⟩
  have stored : ClauseRow w ps b n e := by
    obtain ⟨t,slot,order⟩ := checked.free.order
    obtain ⟨f,result,properties⟩ := checked.free.data
    obtain ⟨scope,block,decls,o,ne,fields⟩ :=
      (checked.parent.grow path.toGrows).outside checked.distinct new
    refine ⟨⟨t,path.tables _ _ slot,order⟩,⟨f,?_,properties⟩,?_,?_,
      ⟨scope,block,decls,o,ne,fields⟩,⟨new,Arena.written site new,by simp [new,Arena.list,empty]⟩,
      (Produced.put row b (List.getElem?_eq_some_iff.mp get).choose new).represents⟩
    · simp [w,z,deposit,path.families,result]
    · simp [w,z,deposit,path.groups,checked.groups]
    obtain ⟨vs,hit,valid⟩ := checked.formals
    exact ⟨vs,by simpa [w,z,deposit,path.patterns] using hit,valid⟩
  have cost : charge w ≤ 5 + 4 * ts.length := by
    have bill := path.cost
    rw [checked.cost] at bill
    exact (depositCharge q b new).le.trans bill
  have room : charge w < Usize.max := by omega
  obtain ⟨tree,d,run,final,size'⟩ := putClause pos stored room r c ok
  let done := {w with tree := tree,declarations := d}
  have step : Parser.drive {z with stack := s} text = Parser.drive done text :=
    link _ (by simp [dispatch,Parser.parse_body]; exact run)
  refine ⟨done,drive.trans step,left,⟨pos.clean,pos.clock,pos.bound,pos.live,pos.fill,pos.nested,
    pos.quiet⟩,path.returns,size'.le.trans (by omega),final,?_⟩
  exact (filed_width stored room run).le.trans ((put_width site cap n).le.trans paid)

/-! ## Root output and publication -/

private def DeclarationsReady (m : Parser) :=
  m.declarations.tables.val[(0#usize).val]? = some Machine.table ∨
    ∃ a : syntax.Application, FiledRow m a.parameters.val a.body a.name

/-- Publishing the one waiting family edits declarations and groups only. -/
private theorem publish_width (ready : DeclarationsReady m) (g : Grows m q)
    (root : Unfilled m 0#usize baseBody []) (v : Vec raw.Node) (s : parser.Stack) :
    let z := {deposit q baseBody.output v with stack := s}
    ∃ t, groups.Parser.complete_groups z (occupied rootScope) = .ok {z with tree := t} ∧
      widths t = widths z.tree := by
  let z := {deposit q baseBody.output v with stack := s}
  rcases ready with tab | ⟨a,filed⟩
  · exact ⟨_,Machine.unused z (scope := occupied rootScope) (g.tables _ _ tab) rfl,rfl⟩
  have saved := protectedClause (a := a) filed g v
  obtain ⟨x,idx,_⟩ := saved.group
  let t := setGroup z.tree 0#usize (ordinaryGroup x)
  have classify := assignGroup (m := z) saved.info idx
  have slot : t.bodies.val[(0#usize).val]? = some baseBody := g.bodies _ _ root.scope
  have cap : baseBody.declarations.val.length < Usize.max := by
    rw [root.decls]; have := RustM2.room; simp; omega
  exact ⟨_,organize saved.order classify (Arena.declare slot (.Clauses 0#usize) cap),rfl⟩

private theorem last_row {scope : ScopeState} {P issue}
    (read : Reads p ts P (issue := issue)) (seg : Segment p i l ts) (a : At p m i)
    (start : Lead (p.word i).kind) (pos : 0 < ts.length) (len : i+ts.length = p.words.length)
    (range : p.words.length ≤ 4096) (flat : m.input.nesting.val = 0)
    (depth : m.input.maximum.val = 8192) (cost : charge m ≤ 7 + 4 * 4096)
    (frames : Machine.Pending m.stack [.Body (.Scope scope)])
    (base : scope = rootScope ∨ scope = occupied rootScope)
    (first : scope.items = false ∨ (p.word i).line.val ≠ (p.word (i-1)).line.val)
    (root : Unfilled m 0#usize baseBody []) (ready : DeclarationsReady m)
    (history : Recorded issue m.input.notes) :
    ∃ z, Parser.drive m text = .ok z ∧ widths z.tree ≤ widths m.tree + ts.length := by
  have huge := RustM2.room
  have useRoot : Unfilled m scope.body baseBody [] := by rcases base with rfl | rfl <;> exact root
  have begin := useRoot.start (text := text) a start.start first
  have eof := (p.final _).mpr (le_refl _)
  obtain ⟨q,n,step,path,last,paid,_⟩ := expression (text := text)
    (after := fun _ => True) (issue := issue)
    (xs := rowFrames baseBody scope) read seg a start pos len.le
    (by simp [len,eof,Machine.Boundary]) (by omega) (by omega)
    (by simp [rowFrames]; omega) trivial history
  have grow : Grows m q := by
    have g := path.toGrows
    cases issue
    · exact g
    exact g.replace m.input q.input
  have end' := (at_origin a).travel path (Nat.le_add_right _ _) len.le
  rw [len] at end'
  obtain ⟨v,get,empty⟩ := (root.grow grow).fields
  have cap : v.val.length < Usize.max := by rw [empty]; simp; omega
  have put := putLast (text := text) (xs := [.Body (.Scope (occupied scope))])
    (out := baseBody.output) end'.clean.toAligned end'.live last get cap .Many
    (by simp [end'.endKind]) (by simp [end'.endKind]) (.inl (by simp [end'.endKind,starts]))
  let w := Arena.snoc v n cap
  let y := deposit q baseBody.output w
  obtain ⟨s,waiting,drive⟩ := begin.trans (step.trans put) _ frames
  have same : occupied scope = occupied rootScope := by rcases base with rfl | rfl <;> rfl
  rw [same] at waiting
  obtain ⟨u,done,next⟩ := nextFrame (m := {y with stack := s}) text end'.live waiting
  obtain ⟨tree,finish,width⟩ := publish_width ready grow root w u
  let z := {y with stack := u, tree := tree}
  have close : Parser.drive {y with stack := s} text = Parser.drive z text := by
    apply next
    have final : At p y p.words.length := end'.deposit _ _
    simp [dispatch,Parser.parse_body,Parser.row,current final.clean.toAligned,
      sameKind,final.endKind]
    exact finish
  exact ⟨z,drive.trans (close.trans (return_empty text done)),
    width.le.trans ((put_width get cap n).le.trans paid)⟩

/-! ## From M2 source to the returned raw document -/

/-- Count every physical entry against the significant terminals of the
worksheet. The scanner bounds their number by the UTF-16 source length.
This includes inputs with a reported issue, even when recovery appends a
placeholder after a trailing comma. -/
theorem source_widths_le_length {t : Text} {doc : Parsed} {d : raw.Document} (input : Input t doc)
    (read : parser.parse t MAX_NOTICES .Native = .ok d) :
    (d.tree.bundles.val.map fun v => v.val.length).sum +
      (d.tree.links.val.map fun v => v.val.length).sum ≤ t.val.length := by
  obtain ⟨p,tape,o,s,bag,nums,parse,aligned,script,short,owed,stack,log,_⟩ :=
    prepared input MAX_NOTICES .Native
  rw [parse] at read
  let r := Recovery.initial tape bag .Native o
  have range := short.trans input.length
  suffices ∃ z, Parser.drive (Machine.root r nums s) t = .ok z ∧ widths z.tree ≤ p.words.length by
    obtain ⟨z,drive,bound⟩ := this
    rw [ParserRoom.arena drive read]
    exact bound.trans short
  cases script with
  | @literal l ts _ u leaf stream =>
    have len : ts.length = p.words.length := by simpa using congrArg List.length stream.symm
    have tokens : Segment p 0 l ts := segment (p := p) [] [] (by simpa using stream)
    let m := Machine.root r nums s
    have a : At p m 0 := by
      refine ⟨aligned,rfl,Nat.zero_le _,rfl,rfl,?_,(leafQuiet leaf).tail tokens (by omega)⟩
      change o.paren.val ≤ (0#usize).val
      simp [owed.paren]
    obtain ⟨z,run,bound⟩ := last_row (text := t) (scope := rootScope) (issue := none)
      (leaves leaf) tokens a
      (lead leaf tokens) (leafLength leaf) (by omega) range rfl rfl
      (by rw [baseCost]; decide) stack (.inl rfl) (.inl rfl) (unfilled _ _ _)
      (.inl (blankTable _ _ _)) trivial
    have blank : widths m.tree = 0 := rfl
    exact ⟨z,run,by omega⟩
  | @use first second n u end' eq callee left z ps bs args issue params body arguments
      head leaf items later stream =>
    let app : syntax.Application := ⟨n,params,body,callee,RustM2.extent callee z,arguments⟩
    obtain ⟨tokens,lex,gram⟩ := input.grammar
    have source := Elab.facts input.length lex gram
    have closed : Closed t app issue := input.closed
    obtain ⟨front,back,len,silent⟩ := scopeLines stream leaf items
    have begin : Point p r 0 := ⟨aligned,rfl,Nat.zero_le _,rfl⟩
    have count := countBinders head
    have few : params.val.length ≤ 4096 := by omega
    obtain ⟨c,m,start,index,h,same,close,next,title,region⟩ :=
      readHead begin (by change 0 + 1 ≤ (8192 : Nat); decide) front input.length
        source.decl few source.parameters head s nums
    obtain ⟨frame,waiting,drive⟩ := start _ (show Machine.Pending (Machine.root r nums s).stack
      [Machine.start] from stack)
    obtain ⟨rest,pending,link⟩ := nextFrame (m := {m with stack := frame}) t h.pos.live waiting
    have state : Header p {m with stack := rest} params.val c.val := by
      rw [index]
      exact ⟨h.pos,h.vacant,h.tables,h.tree,h.len,h.items⟩
    have notes : Retains m.input.notes [] 1000 := by
      rw [same]
      simpa [r,Recovery.initial,MAX_NOTICES] using log
    obtain ⟨q,facts,b,get,ready,ok,checked,pos,history,backward⟩ := finishParameters state
      (by omega) close next input.length source.parameters closed.unique few notes
      (by rw [same]; rfl) pending
    have dispatchHead : Parser.drive {m with stack := frame} t = Parser.drive q t :=
      link _ (by simp [dispatch,Parser.parse_body,get])
    have zero := checked_width state get checked
    rw [index] at pos region
    have a : At p q (2+ps.length+2) := by
      refine ⟨pos.clean,pos.clock,pos.bound,pos.live,?_,?_,silent⟩
      · rw [backward,same]; rfl
      rw [backward,same]
      change o.paren.val ≤ (0#usize).val
      simp [owed.paren]
    have useSite : Segment p (2+ps.length+2+bs.length) second
        (⟨.Name,callee⟩ :: ⟨.Open,left⟩ :: (args ++ [⟨.Close,z⟩])) := by
      simpa [invocation] using back
    obtain ⟨kind,newLine⟩ := onNextLine region (leafLength leaf) later useSite
    obtain ⟨y,bodyRun,returning,atCall,quiet,cost,filed,paid⟩ :=
      body_row (text := t) a ready checked ok leaf region kind newLine (by omega) range
        (by rw [backward,same]; rfl) (by rw [backward,same]; rfl)
    rw [title] at filed
    have callLen : (invocation callee left args z).length = args.length + 3 := by
      simp [invocation]
    have lead' : Lead (p.word (2+ps.length+2+bs.length)).kind := by simp [kind,Lead]
    obtain ⟨w,run,bound⟩ := last_row (text := t) (scope := occupied rootScope) (issue := issue)
      (P := call_output callee z arguments.val) (call_rows (argument_rows range items)) back atCall
      lead' (by omega) (by omega) range
      (by rw [quiet,backward,same]; rfl) (by rw [quiet,backward,same]; rfl)
      (by omega) returning (.inr rfl) (.inr newLine) filed.parent (.inr ⟨app,filed⟩) (by
        rw [quiet]
        cases issue
        · exact trivial
        refine ⟨_,history,?_⟩
        have := RustM2.room
        unfold headErrors
        split <;> simp <;> omega)
    exact ⟨w,drive.trans (dispatchHead.trans (bodyRun.trans run)),by omega⟩

/-- The worksheet size premise for a clean M2 input. -/
theorem source_sheet_widths {t : Text} {p : Parsed} {d : raw.Document} (input : Input t p)
    (_clean : issueFor p = none) (read : parser.parse t MAX_NOTICES .Native = .ok d) :
    (d.tree.bundles.val.map fun v => v.val.length).sum +
      (d.tree.links.val.map fun v => v.val.length).sum ≤ 67108864 :=
  (source_widths_le_length input read).trans (input.length.trans (by decide))

end RustM4.Sheet.SourceSheetWidths
