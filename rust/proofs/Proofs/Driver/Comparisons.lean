import Proofs.Driver.OpenSlots
import Proofs.Driver.Operators

/-! A comparison has a single ordered vector of operators and right operands. Only its owning frame can add a link. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {r : Mask} {t u : raw.Tree} {v : Reader}

variable {e : Term}

open Arena

variable {id : raw.Chain} {links : List Link}

def linkAmount (links : List Link) := bulk (Grammar.chain links)

theorem linkCons (op : Kind) (e : Term) (links : List Link) :
    linkAmount ((op,e)::links) = amount e + linkAmount links := by
  simp [linkAmount,Grammar.chain,bulk_cons,amount]

theorem linkAppend (links : List Link) (op : Kind) (e : Term) :
    linkAmount (links ++ [(op,e)]) = linkAmount links + amount e := by
  induction links with
  | nil => simp [linkAmount,Grammar.chain,bulk_cons,bulk_nil,amount]
  | cons pair tail ih =>
    cases pair
    rw [List.cons_append,linkCons,linkCons,ih,Nat.add_assoc]

theorem linkCount (links : List Link) : links.length ≤ linkAmount links := by
  induction links with
  | nil => simp
  | cons head links ih =>
    obtain ⟨op,e⟩ := head
    rw [List.length_cons,linkCons]
    have := positive e
    omega

def WrittenLinks (r : Mask) (t : raw.Tree) (id : raw.Chain) (links : List Link) : Prop :=
  ∃ v, t.links.val[id.val]? = some v ∧ Saved r t (.links v.val) (.links links)

theorem WrittenLinks.grow (h : WrittenLinks r t id links) (big : Extends t u) :
    WrittenLinks r u id links := by
  obtain ⟨v,get,read⟩ := h
  exact ⟨v,big.links get,read.grow big⟩

theorem WrittenLinks.seal (h : WrittenLinks (protect r (.links id)) t id links)
    (fresh : ¬r (.links id)) : Saved r t (.chain id) (.links links) := by
  obtain ⟨v,get,read⟩ := h
  intro u hold
  exact .chain (hold.links get fresh) (read.close hold)

theorem links_snoc {ns : List raw.Link} (h : Reads t (.links ns) (.links links))
    {n : raw.Node} (node : Reads t (.node n) (.term e)) (op : Kind) :
    Reads t (.links (ns ++ [⟨op,n⟩])) (.links (links ++ [(op,e)])) := by
  induction links generalizing ns with
  | nil =>
    cases h
    exact .links_cons node .links_nil
  | cons pair links ih =>
    cases h with
    | links_cons val tail => exact .links_cons val (ih tail)

theorem links_equal {ns : List raw.Link} (h : Reads t (.links ns) (.links links)) :
    ns.length = links.length := by
  induction links generalizing ns with
  | nil => cases h; rfl
  | cons pair links ih =>
    cases h with
    | links_cons val tail => exact congrArg Nat.succ (ih tail)

theorem chainEmpty (t : raw.Tree) (room : t.links.val.length < Usize.max) :
    raw.Tree.chain t = .ok (fresh t.links,
      {t with links := snoc t.links (alloc.vec.Vec.new raw.Link) room}) := by
  simp [raw.Tree.chain,Arena.append _ _ room,fresh]

theorem addLink {v : Vec raw.Link}
    (h : t.links.val[id.val]? = some v) (op : Kind) (x : raw.Node)
    (room : v.val.length < Usize.max) :
    raw.Tree.link t id op x =
      .ok {t with links := write t.links id (snoc v ⟨op,x⟩ room)} := by
  change t.links.slice.val[id.val]? = some v at h
  simp [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut,h,Arena.append _ _ room,write]

end

/-! Fresh comparison storage preserves all prior readings. -/

section

variable {w : SourceFile} {r : Mask} {p : Point}

variable {m q : Parser}

open Arena

variable {links : List Link}

def addEmpty (m : Parser) (room : m.tree.links.val.length < Usize.max) : Parser :=
  {m with tree := {m.tree with links := snoc m.tree.links (alloc.vec.Vec.new raw.Link) room}}

theorem openLinks (h : Live w r p m) (room : m.tree.links.val.length < Usize.max) :
    let i := fresh m.tree.links
    let mask := protect r (.links i)
    let q := addEmpty m room
    Live w mask p q ∧ Base m q ∧ ¬ existsAt m.tree (.links i) ∧
      WrittenLinks mask q.tree i [] ∧ bill q p = bill m p+1 := by
  dsimp only
  have grow : Extends m.tree (addEmpty m room).tree :=
    ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => earlier h _ room,fun _ _ h => h,
      fun _ _ h => h,fun _ _ h => h⟩
  have fresh' : ¬ existsAt m.tree (.links (fresh m.tree.links)) := by simp [existsAt,index]
  refine ⟨?_,⟨grow,fun _ _ h => h,fun _ _ h => h⟩,fresh',?_,?_⟩
  · apply remask h fresh' grow rfl
    · simp [addEmpty,existsAt,index,list]
    intro k now
    cases k <;> simp [addEmpty,existsAt,list] at * <;> omega
  · exact ⟨_,newest m.tree.links _ room,fun _ _ => .links_nil⟩
  simp [addEmpty,bill,list];omega

end

/-! Pushing a link updates only a chain allocated by this comparison. All existing nodes and the caller's storage remain intact. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

variable {m q : Parser} {e : Term}

open Arena

variable {id : raw.Chain} {links : List Link}

theorem freshOutside (h : Live w r p m) {k : Slot} (fresh : ¬existsAt m.tree k) : ¬r k :=
  fun active => fresh (h.ownedSlots k active)

theorem write_link_base {v : Vec raw.Link}
    (earlier : Base m q) (fresh : ¬existsAt m.tree (.links id)) :
    Base m {q with tree := {q.tree with links := write q.tree.links id v}} := by
  refine ⟨{earlier.toExtends with links := ?_},earlier.tables,earlier.families⟩
  intro i x prev
  have bound := (List.getElem?_eq_some_iff.mp prev).choose
  change ¬ id.val < m.tree.links.val.length at fresh
  change (write _ _ _).val[i]? = some x
  rw [write_val,List.getElem?_set_ne (by omega)]
  exact earlier.links prev

theorem write_link_holds {v : Vec raw.Link} (open' : r (.links id)) :
    Holds t r {t with links := write t.links id v} := by
  refine ⟨fun _ _ h => h,fun _ _ h _ => h,?_,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h⟩
  intro i x prev free
  have ne : id.val ≠ i.val := by
    intro eq
    have same : id = i := by simpa [eqval] using eq
    exact free (same ▸ open')
  simp [write_val,List.getElem?_set_ne ne,prev]

theorem extendLinks {n : raw.Node}
    (live : Live w r p q) (base : Base m q) (fresh : ¬existsAt m.tree (.links id))
    (open' : r (.links id)) (old : WrittenLinks r q.tree id links)
    (room : linkAmount links < Usize.max) (op : Kind)
    (node : Saved r q.tree (.node n) (.term e)) :
    ∃ t, raw.Tree.link q.tree id op n = .ok t ∧
      Live w r p {q with tree := t} ∧ Holds q.tree r t ∧ Base m {q with tree := t} ∧
      WrittenLinks r t id (links ++ [(op,e)]) ∧ bill {q with tree := t} p = bill q p ∧
      t.nodes = q.tree.nodes := by
  obtain ⟨v,get,read⟩ := old
  have count : v.val.length < Usize.max := by rw [links_equal read.read];exact (linkCount _).trans_lt room
  let change := snoc v (⟨op,n⟩ : raw.Link) count
  let t' := {q.tree with links := write q.tree.links id change}
  have hold : Holds q.tree r t' := write_link_holds open'
  refine ⟨t',addLink get op n count,live.transport hold (.refl _ _) rfl ?_,hold,
    write_link_base base fresh,⟨change,?_,?_⟩,?_,rfl⟩
  · intro k active
    have ok := live.ownedSlots k active
    cases k <;> simp [t',existsAt,write_val] at ok ⊢ <;> exact ok
  · have := (List.getElem?_eq_some_iff.mp get).choose
    simp [t',write_val,this]
  · intro u other
    rw [show change.val = _ from list _ _ _]
    exact links_snoc (read.after hold other) (node.after hold other) _
  simp [bill,t',write_val]

end

/-! A pending comparison owns at most one open vector and remembers the maximum depth of its operands. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

abbrev openChain (r : Mask) : Option raw.Chain → Mask
  | none => r
  | some id => protect r (.links id)

def accumulated (e : Term) (links : List Link) :=
  links.foldl (fun n link => max n link.2.site.depth) e.site.depth

def chainWeight (e : Term) (links : List Link) := amount e + linkAmount links

def PartialChain (r : Mask) (m q : Parser)
    (e : Term) (links : List Link) (c : Option raw.Chain) (d : Usize) : Prop :=
  match c with
  | none => links = []
  | some i => d.val = accumulated e links ∧ links ≠ [] ∧
    ¬existsAt m.tree (.links i) ∧ ¬r (.links i) ∧
    WrittenLinks (protect r (.links i)) q.tree i links

structure PendingLinks (w : SourceFile) (r : Mask) (m q : Parser) (a : Point) (e : Term)
    (links : List Link) (first : raw.Node) (c : Option raw.Chain) (d : Usize) : Prop where
  live : Live w (openChain r c) a q
  origin : Base m q
  start : Saved (openChain r c) q.tree (.node first) (.term e)
  partialChain : PartialChain r m q e links c d

structure Compared (w : SourceFile) (r : Mask) (m q : Parser) (a : Point) (size : Nat)
    (y : Parser) (b : Point) (e : Term) : Prop extends Trip w r m a y b where
  ready : Ready r y e
  strict : positionOf a < positionOf b
  cost : Paid q a y b (size+2) (amount e+500)

def Comparisons (w : SourceFile) (i : Nat) :=
  ∀ ⦃r m q p xs e links n c d⦄, i ≤ positionOf p →
    PendingLinks w r m q p e links n c d →
    Layout.priority (w.s.word p.index).kind = 5 →
    Allows w q p xs (chainWeight e links+2) →
    Runs w (Machine.take q (w.s.word p.index)) p
      (.Expr (.Expression 6#usize) :: .Expr (.Compare n c d q.input.at) :: xs)
      (part (.comparisons e links)) xs (Compared w r m q p (chainWeight e links))

variable {links : List Link} {c : Option raw.Chain} {n : raw.Node} {d : Usize}

theorem PendingLinks.grow (h : PendingLinks w r m q p e links n c d)
    (live : Live w (openChain r c) a y) (base : Base q y) :
    PendingLinks w r m y a e links n c d := by
  refine ⟨live,h.origin.trans base,h.start.grow base.toExtends,?_⟩
  have inv := h.partialChain
  cases c with
  | none => exact inv
  | some id =>
    obtain ⟨count,ne,fresh,free,get⟩ := inv
    exact ⟨count,ne,fresh,free,get.grow base.toExtends⟩

theorem Compared.result {size : Nat} (h : Compared w r m m p size q a e) :
    Advanced w r m p (size+2) 500 q a e :=
  ⟨⟨h.toTrip,h.ready,by rw [bonus,ite_eq_left h.strict];exact h.cost⟩,h.strict⟩

abbrev choice (w : SourceFile) (p : Point) : Prop :=
  Layout.priority (w.s.word p.index).kind = 5 ∧ w.s.canContinue p.index = true

end

/-! Continue infix operators only after their first operator makes strict progress. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

theorem again {i : Nat} {rule : Judgement Term} {min : Usize} {size : Nat}
    (operators : Operators w (i+1)) (lo : i ≤ positionOf p)
    (budget : Allows w m p xs (size+8))
    (first : Runs w m p (.Expr (.Operators min)::xs) rule (.Expr (.Operators min)::xs)
      (Advanced w r m p (size+2) 500)) :
    Runs w m p (.Expr (.Operators min)::xs) (rule >>= fun value => part (.infixTail min.val value)) xs
      (ResultOf w r m p (size+8) 400) := by
  apply first.seq
  intro q a x got
  have next : Allows w q a xs (amount x+8) := by
    apply got.allow budget
    rw [bonus,ite_eq_left got.moved];omega
  have cont := operators min (toNext lo got.moved) got.toLive got.placed next
  apply cont.map
  intro y b e done
  refine ⟨got.toTrip.trans done.toTrip,done.placed,?_⟩
  apply got.credit.trans done.paid got.forward done.forward
  unfold bonus;split_ifs <;> omega

theorem operatorsDone (h : Live w r p m)
    (min : Usize) (stop : Layout.priority (w.s.word p.index).kind = 0 ∨
      Layout.priority (w.s.word p.index).kind < min.val ∨ w.s.canContinue p.index = false) :
    Steps w.text m (.Expr (.Operators min) :: xs) m xs := by
  obtain ⟨k,get,eq⟩ := Layout.priorityValue (w.s.word p.index).kind
  apply Steps.keep h.live
  intro s _
  simp [dispatch,Parser.parse_expression,Parser.operators,h.current,get,
    eqval,UScalar.lt_equiv,eq,h.follows]
  grind

end

end RustM3.Driver
