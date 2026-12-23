import Proofs.Fragment.Tape
import Proofs.ApplyEnd

/-! Framing properties for the embedding. Finishing an expression
may allocate private storage. Older indices keep their contents,
and the caller receives its reader back at the next token, with its
delimiter obligations and diagnostic history unchanged. -/

namespace RustM3.Fragment

section

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine

def Keeps {α : Type} (a b : Vec α) :=
  ∀ (i : Nat) x, a.val[i]? = some x → b.val[i]? = some x

namespace Keeps

variable {α : Type} {v w z : Vec α}

theorem refl (v : Vec α) : Keeps v v := fun _ _ h => h

theorem trans (h : Keeps v w) (g : Keeps w z) : Keeps v z :=
  fun i x get => g i x (h i x get)

theorem grow (v : Vec α) (x : α) (room : v.val.length < Usize.max) :
    Keeps v (Arena.snoc v x room) := fun _ _ old => Arena.earlier old _ _

theorem larger (h : Keeps v w) : v.val.length ≤ w.val.length := by
  by_contra! gt
  have bad := h _ _ (List.getElem?_eq_getElem gt)
  simp at bad

theorem change (h : Keeps v w) {i : Usize} (later : v.val.length ≤ i.val) (x : α) :
    Keeps v (write w i x) := by
  intro j u get
  have low := (List.getElem?_eq_some_iff.mp get).choose
  rw [Arena.untouched _ _ _ _ (by omega)]
  exact h _ _ get

end Keeps

def charge (m : Parser) :=
  m.tree.nodes.val.length + m.tree.bundles.val.length +
  m.tree.bodies.val.length + m.declarations.tables.val.length

structure Grows (m q : Parser) : Prop where
  nodes : Keeps m.tree.nodes q.tree.nodes
  bundles : Keeps m.tree.bundles q.tree.bundles
  bodies : Keeps m.tree.bodies q.tree.bodies
  tables : Keeps m.declarations.tables q.declarations.tables
  links : q.tree.links = m.tree.links
  patterns : q.tree.patterns = m.tree.patterns
  groups : q.tree.groups = m.tree.groups
  families : q.declarations.families = m.declarations.families
  holes : q.declarations.holes = m.declarations.holes
  assignments : q.declarations.assignments = m.declarations.assignments
  numbers : q.numbers = m.numbers

structure Trip (m q : Parser) (stop count : Nat) : Prop extends Grows m q where
  cost : charge q ≤ charge m + 4*count
  clock : q.input.at.val = stop
  returns : q.input = {m.input with «at» := q.input.at}

structure At (p : Page) (m : Parser) (i : Nat) : Prop where
  clean : Clean p m.input.tape
  clock : m.input.at.val = i
  bound : i ≤ p.words.length
  live : m.input.stopped = false
  fill : m.input.fill = none
  nested : m.input.owed.paren.val ≤ m.input.nesting.val
  quiet : NoDeclarations p i

variable {p : Page} {m q r : Parser} {i j k l : Nat}

theorem Grows.refl (m : Parser) : Grows m m :=
  ⟨.refl _,.refl _,.refl _,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Grows.trans (h : Grows m q) (e : Grows q r) : Grows m r :=
  ⟨h.nodes.trans e.nodes,h.bundles.trans e.bundles,h.bodies.trans e.bodies,h.tables.trans e.tables,
    e.links.trans h.links,e.patterns.trans h.patterns,e.groups.trans h.groups,
    e.families.trans h.families,e.holes.trans h.holes,e.assignments.trans h.assignments,
    e.numbers.trans h.numbers⟩

theorem Grows.appendNode (h : Grows m q) (e : raw.Expr)
    (room : q.tree.nodes.val.length < Usize.max) :
    Grows m {q with tree := {q.tree with nodes := Arena.snoc q.tree.nodes e room}} :=
  {h with nodes := h.nodes.trans (Keeps.grow q.tree.nodes e room)}

theorem Grows.writeOut (h : Grows m q) {n : raw.Bundle}
    (after : m.tree.bundles.val.length ≤ n.val) (v : Vec raw.Node) :
    Grows m {q with tree := {q.tree with bundles := write q.tree.bundles n v}} :=
  {h with bundles := h.bundles.change after v}

theorem Trip.trans (h : Trip m q i k) (e : Trip q r j l) : Trip m r j (k+l) := by
  refine ⟨h.toGrows.trans e.toGrows,?_,e.clock,?_⟩
  · have := h.cost;have := e.cost;omega
  rw [e.returns]
  conv => lhs;rw [h.returns]

theorem At.le (a : At p m i) : m.input.at.val ≤ m.input.tape.end.val := by
  rw [a.clock,a.clean.last];exact a.bound

theorem At.silent (a : At p m i) : reader.Reader.declares m.input = .ok false := by
  apply NoDeclarations.silent _ a.clean.indexed
  rw [a.clock];exact a.quiet

theorem At.head (a : At p m i) :
    (a.clean.toAligned.cell m.input.at.val).head = .None := by
  rw [a.clock];exact a.quiet.peek a.clean.indexed

theorem At.travel (a : At p m i) (h : Trip m q j k) (lo : i ≤ j) (hi : j ≤ p.words.length) :
    At p q j := by
  refine ⟨?_,h.clock,hi,?_,?_,?_,a.quiet.after lo⟩
  all_goals rw [h.returns]
  · exact a.clean
  · exact a.live
  · exact a.fill
  exact a.nested

theorem At.next (a : At p m i) (ne : (p.word i).kind ≠ .EndOfFile) :
    i < p.words.length ∧ (inc m.input.at).val = i+1 := by
  have lt := lt_of_not_ge (mt (p.final i).mpr ne)
  exact ⟨lt,(a.clean.toAligned.ahead a.le).trans (by rw [a.clock])⟩

theorem At.advance (a : At p m i) (ne : (p.word i).kind ≠ .EndOfFile) :
    Recovery.consumed m.input (p.word m.input.at.val) =
      {m.input with «at» := inc m.input.at} := by
  simp [a.clock,Recovery.consumed,ne,Recovery.fault,a.clean.intact i (a.next ne).1]

theorem enough (bound : charge m + 4 ≤ Usize.max) :
    Space m ∧ m.tree.nodes.val.length < Usize.max := by
  unfold charge at bound
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

end

/-! Each successful parenthesis pair restores the parent’s live weight and counters. No token of the containing production is consumed. -/

section

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

variable {p : Page} {m q : Parser} {i j : Nat}

def opening (r : Reader) (w : Usize) :=
  {under r w with «at» := inc r.at, owed := {r.owed with paren := inc r.owed.paren}}

theorem At.begin (a : At p m i) (op : (p.word i).kind = .LParen) (w : Usize)
    (fits : m.input.nesting.val + w.val ≤ m.input.maximum.val) :
    Reader.begin (consumed m.input (p.word m.input.at.val)) .Paren w =
      .ok (true,opening m.input w) := by
  rw [a.advance (by simp [op])]
  rw [Reader.begin,(entered {m.input with «at» := inc m.input.at} w fits).1]
  simp [Owed.enter,lift,under,opening,inc]

theorem At.opened (a : At p m i) (op : (p.word i).kind = .LParen) (w : Usize)
    (fits : m.input.nesting.val + w.val ≤ m.input.maximum.val)
    (pos : 0 < w.val) (room : Space m) :
    At p (inside m (opening m.input w) false room) (i+1) := by
  obtain ⟨le,eq⟩ := a.next (by simp [op])
  refine ⟨a.clean,eq,le,a.live,a.fill,?_,a.quiet.after (by omega)⟩
  change (inc m.input.owed.paren).val ≤ (under m.input w).nesting.val
  have sm := m.input.maximum.hmax
  simp at sm
  have low := a.nested
  rw [(entered _ w fits).2]
  unfold inc
  rw [add_val _ _ (by simp [Usize.max,Usize.numBits];omega)]
  simp;omega

theorem returnCount (r : Reader) (w : Usize)
    (small : r.owed.paren.val ≤ r.nesting.val)
    (fits : r.nesting.val + w.val ≤ r.maximum.val) (pos : 0 < w.val) :
    Owed.exit (opening r w).owed .Paren = .ok r.owed := by
  have sm := r.maximum.hmax
  simp at sm
  have restored : core.num.Usize.saturating_sub (inc r.owed.paren) 1#usize = r.owed.paren := by
    rw [eqval,sub_val,inc,add_val _ _ (by simp [Usize.max,Usize.numBits];omega)]
    simp
  simp [Owed.exit,lift,opening,restored]

theorem At.finish (a : At p m i) (b : At p q j) (w : Usize)
    (fits : m.input.nesting.val + w.val ≤ m.input.maximum.val) (pos : 0 < w.val)
    (path : q.input = {opening m.input w with «at» := q.input.at})
    (cl : (p.word j).kind = .RParen) :
    Reader.finish q.input .Paren w = .ok {m.input with «at» := inc q.input.at} := by
  let r := {m.input with «at» := q.input.at}
  have pop : Owed.exit (over q.input w).owed .Paren = .ok m.input.owed := by
    rw [path];exact returnCount m.input w a.nested fits pos
  have back : {over q.input w with owed := m.input.owed} = r := by
    conv => lhs;rw [path]
    have eq := balanced m.input w fits
    change {over (under m.input w) w with «at» := q.input.at,owed := m.input.owed} = r
    rw [eq]
  have look : Reader.current r = .ok (p.word j) := by
    simpa only [r,b.clock] using current (r := r) a.clean.toAligned
  have dec : Owed.decide m.input.owed .Paren (p.word j) = .ok .Here := by
    simp [Owed.decide,End.kind,sameKind,cl]
  have pull := move _ _ look
  have advance : consumed r (p.word j) = {m.input with «at» := inc q.input.at} := by
    have le := (b.next (by simp [cl])).1
    simp [r,consumed,cl,fault,a.clean.intact j le]
  simp only [Reader.finish,(exit q.input w).1,bind_ok,pop,back,look,dec,pull,advance]
  rfl

end

/-! Fresh body, output, open list and declaration table are preserved across the enclosed expression. Depositing an item changes only that output. -/

section

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

variable {p : Page} {m q : Parser} {i j : Nat}

open parser.declarations

def inner (m : Parser) (room : Space m) : raw.Scope :=
  Arena.vacant (Arena.fresh m.tree.bundles) (Arena.fresh (items m room).bundles) false

structure Enclosure (m q : Parser) (room : Space m) (ns : List raw.Node) : Prop where
  scope : q.tree.bodies.val[(Arena.fresh m.tree.bodies).val]? = some (inner m room)
  table : q.declarations.tables.val[(Arena.fresh m.declarations.tables).val]? = some Machine.table
  opens : Fields q.tree (inner m room).opens []
  fields : Fields q.tree (Arena.fresh m.tree.bundles) ns

theorem enclosure (m : Parser) (r : Reader) (room : Space m) :
    let q := inside m r false room
    Enclosure m q room [] ∧ Grows m q ∧ charge q = charge m + 4 := by
  have two := room.bundles
  have one : m.tree.bundles.val.length < Usize.max := by omega
  have last : (items m room).bundles.val.length < Usize.max := by simp [items,Arena.list];omega
  let v := alloc.vec.Vec.new raw.Node
  have out := Arena.newest m.tree.bundles v one
  have op := Arena.newest (items m room).bundles v last
  refine ⟨⟨Arena.newest _ _ room.scope,Arena.newest _ _ room.table,⟨v,op,rfl⟩,
    ⟨v,Arena.earlier out v last,rfl⟩⟩,
    ⟨Keeps.refl _,(Keeps.grow m.tree.bundles v one).trans (Keeps.grow (items m room).bundles v last),
      Keeps.grow _ _ room.scope,Keeps.grow _ _ room.table,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  simp [charge,inside,container,items,extend,Arena.addBody,Arena.list]
  omega

variable {room : Space m} {r : Parser} {ns : List raw.Node}

theorem Enclosure.later (h : Enclosure m q room ns) (g : Grows q r) : Enclosure m r room ns := by
  obtain ⟨v,o,e⟩ := h.opens
  obtain ⟨u,i,t⟩ := h.fields
  exact ⟨g.bodies _ _ h.scope,g.tables _ _ h.table,⟨v,g.bundles _ _ o,e⟩,⟨u,g.bundles _ _ i,t⟩⟩

def deposit (q : Parser) (out : raw.Bundle) (u : Vec raw.Node) :=
  {q with tree := {q.tree with bundles := write q.tree.bundles out u}}

theorem Enclosure.deposit (h : Enclosure m q room ns) {v : Vec raw.Node}
    (get : q.tree.bundles.val[(Arena.fresh m.tree.bundles).val]? = some v)
    (u : Vec raw.Node) :
    Enclosure m (deposit q (Arena.fresh m.tree.bundles) u) room u.val := by
  obtain ⟨o,site,empty⟩ := h.opens
  refine ⟨h.scope,h.table,⟨o,?_,empty⟩,⟨_,Arena.written get u,rfl⟩⟩
  change (write q.tree.bundles (Arena.fresh m.tree.bundles) u).val[(inner m room).opens.val]? = some o
  rw [Arena.untouched _ _ _ _ (by simp [inner,Arena.vacant,items,Arena.index,Arena.list])]
  exact site

theorem depositCharge (q : Parser) (out : raw.Bundle) (u : Vec raw.Node) :
    charge (deposit q out u) = charge q := by
  simp [charge,deposit,write_val]

theorem At.deposit (a : At p q j) (out : raw.Bundle) (u : Vec raw.Node) :
    At p (deposit q out u) j :=
  ⟨a.clean,a.clock,a.bound,a.live,a.fill,a.nested,a.quiet⟩

theorem At.leaf (a : At p m i) (ne : (p.word i).kind ≠ .EndOfFile) (f : raw.Form)
    (room : m.tree.nodes.val.length < Usize.max) :
    Trip m (leaf m (p.word m.input.at.val) f room) (i+1) 1 := by
  refine ⟨⟨Keeps.grow _ _ room,.refl _,.refl _,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · simp [Machine.leaf,yieldAt,Machine.take,charge,Arena.list];omega
  · simp only [Machine.leaf,yieldAt,Machine.take,a.advance ne];exact (a.next ne).2
  simp only [Machine.leaf,yieldAt,Machine.take,a.advance ne]

theorem At.node (m : Parser) (f : raw.Form) (s : Span) (depth : Usize)
    (size : m.tree.nodes.val.length < Usize.max) :
    Grows m (yieldAt m f s depth size) ∧ charge (yieldAt m f s depth size) = charge m + 1 := by
  refine ⟨⟨Keeps.grow _ _ size,.refl _,.refl _,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  simp [charge,yieldAt,Arena.list];omega

end

/-! The raw image of a leaf is stable under closing a redundant group and writing into an older output list. -/

section

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

variable {m q : Parser} {i k : Nat}

/-- The parent's output bundle already exists. Closing a redundant
group stores a new extent with exactly the same reference or call. -/
inductive Produced (t : raw.Tree) (base : Nat) :
    Bool → raw.Node → syntax.Expression → Prop where
  | literal {arg n v s} :
    t.nodes.val[n.val]? = some ⟨constant v,some s,some s,0#usize⟩ →
    Produced t base arg n ⟨.Literal v,s⟩
  | refer {n s id} :
    t.nodes.val[n.val]? = some ⟨.Resolve id,some id,some s,0#usize⟩ →
    Produced t base false n ⟨.Reference id,s⟩
  | nullary {n s id callee args} :
    t.nodes.val[n.val]? = some ⟨.Call callee args,some s,some s,inc 0#usize⟩ →
    Name t callee id → Fields t args [] → callee.val < n.val → base ≤ args.val →
    Produced t base true n ⟨.Nullary id,s⟩

variable {arg : Bool} {n : raw.Node} {e : syntax.Expression} {base : Nat} {t : raw.Tree}

theorem Produced.represents (h : Produced t base arg n e) : Expression t arg n e := by
  cases h with
  | literal g => exact .literal ⟨_,g⟩
  | refer g => exact .param ⟨_,g⟩
  | nullary g c f _ _ => exact .call ⟨_,g⟩ c f

theorem Produced.rebase (h : Produced t base arg n e) (low : i ≤ base) :
    Produced t i arg n e := by
  cases h with
  | literal g => exact .literal g
  | refer g => exact .refer g
  | nullary g c f lt ge => exact .nullary g c f lt (low.trans ge)

theorem Produced.put (h : Produced t base arg n e) (out : raw.Bundle) (low : out.val < base)
    (u : Vec raw.Node) :
    Produced {t with bundles := write t.bundles out u} base arg n e := by
  cases h with
  | literal g => exact .literal g
  | refer g => exact .refer g
  | nullary g c f lt ge =>
    obtain ⟨v,get,empty⟩ := f
    refine .nullary g c ⟨v,?_,empty⟩ lt ge
    simp only
    rw [Arena.untouched _ _ _ _ (by omega),get]

theorem Produced.group (h : Produced t base arg n e) (s : Span)
    (room : t.nodes.val.length < Usize.max) :
    ∃ a : raw.Expr, t.nodes.val[n.val]? = some a ∧ Arena.Redundant a.form ∧
      Produced {t with nodes := Arena.snoc t.nodes (Arena.widened a s) room} base arg
        (Arena.fresh t.nodes) ⟨e.term,s⟩ := by
  cases h with
  | @literal arg n v u g =>
    cases v <;> exact ⟨_,g,trivial,.literal (Arena.newest _ _ room)⟩
  | refer g => exact ⟨_,g,trivial,.refer (Arena.newest _ _ room)⟩
  | @nullary n u id callee args g c f lt ge =>
    have below := (List.getElem?_eq_some_iff.mp g).choose
    refine ⟨_,g,trivial,.nullary (Arena.newest _ _ room) ?_ f
      (by rw [Arena.index];omega) ge⟩
    obtain ⟨chain,get⟩ := c
    exact ⟨chain,Arena.earlier get _ room⟩

theorem Produced.argument (h : Produced t base true n e) :
    ∃ a : raw.Expr, t.nodes.val[n.val]? = some a ∧ a.span = some e.span ∧ a.chain.val < 256 := by
  cases h with
  | literal g => exact ⟨_,g,rfl,by dsimp only;decide⟩
  | nullary g _ _ _ _ =>
    exact ⟨_,g,rfl,by change (inc 0#usize).val < 256;rw [inc_val _ (by have := RustM2.room;simp;omega)];decide⟩

structure Done (m q : Parser) (i k : Nat) (arg : Bool) (e : syntax.Expression) (n : raw.Node)
    : Prop extends Trip m q (i+k) k where
  last : q.result = some n
  fresh : m.tree.nodes.val.length ≤ n.val
  row : Produced q.tree m.tree.bundles.val.length arg n e

end

end RustM3.Fragment
