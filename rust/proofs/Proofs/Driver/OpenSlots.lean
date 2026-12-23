import Proofs.Driver.Actions

/-! Opening and sealing a parser-owned slot preserves all older references, diagnostic payloads and completed families. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v z : Reader}

variable {m : Parser}

variable {mask : Mask} {d : declarations.Declarations}

def Preserves (r : Mask) (t : raw.Tree) (mask : Mask) : Prop :=
  ∀ k, existsAt t k → mask k → r k

theorem Preserves.refl (r : Mask) (t : raw.Tree) : Preserves r t r := fun _ _ h => h

theorem Preserves.openNew {k : Slot} (fresh : ¬ existsAt t k) : Preserves r t (protect r k) := by
  rintro z h (ok|rfl)
  · exact ok
  contradiction

theorem Preserves.closing (r : Mask) (t : raw.Tree) (k : Slot) : Preserves (protect r k) t r :=
  fun _ _ h => .inl h

theorem At.transport (h : At w r t p v) (include' : Holds t r u) (still : Preserves r t mask) :
    At w mask u p v := by
  obtain ⟨ds,messages,history⟩ := h.history
  exact ⟨h.toCursor,⟨⟨ds,messages.weaken include' still,history⟩,h.first,h.count⟩,h.live⟩

theorem Certified.transport (h : Certified r t d) (keep : Holds t r u) (still : Preserves r t mask)
    (groups : u.groups = t.groups) : Certified mask u d := by
  intro i g get tag
  rw [groups] at get
  have allocated : existsAt t (.group i) := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨free,f,k,h,s,cs,family,fact,loc,bs⟩ := h i g get tag
  exact ⟨fun used => free (still _ allocated used),f,k,h,s,cs,family,fact,loc,bs.weaken keep still⟩

theorem Live.transport (h : Live w r p m)
    (keep : Holds m.tree r u) (still : Preserves r m.tree mask) (groups : u.groups = m.tree.groups)
    (allocated : ∀ k, mask k → existsAt u k) : Live w mask p {m with tree := u} :=
  ⟨h.toAt.transport keep still,h.numbers,h.holes,h.assignments,
    h.groups.trans (by rw [groups]),h.cert.transport keep still groups,allocated⟩

theorem Live.close {k : Slot} (h : Live w (protect r k) p m) : Live w r p m :=
  h.transport (Holds.now _ _) (Preserves.closing _ _ _) rfl (fun z used => h.ownedSlots z (.inl used))

theorem remask {k : Slot} (h : Live w r p m) (fresh : ¬ existsAt m.tree k)
    (keep : Extends m.tree u) (groups : u.groups = m.tree.groups)
    (new : existsAt u k) (loaded : ∀ z, existsAt m.tree z → existsAt u z) :
    Live w (protect r k) p {m with tree := u} := by
  apply h.transport (supports keep r) (Preserves.openNew fresh) groups
  rintro z (ok|rfl)
  · exact loaded z (h.ownedSlots z ok)
  exact new

end

/-! Output slots, argument lists and selectors share a growable bundle. Only its owning frame writes to it. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

variable {m q : Parser} {e : Term}

open Arena

variable {id : raw.Bundle} {es : List Term}

theorem itemCount (es : List Term) : es.length ≤ amounts es := by
  induction es with
  | nil => simp
  | cons x es ih =>
    rw [totalAmount] at ih ⊢
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := positive x
    omega

def WrittenItems (r : Mask) (t : raw.Tree) (id : raw.Bundle) (es : List Term) : Prop :=
  ∃ v, t.bundles.val[id.val]? = some v ∧ Saved r t (.nodes v.val) (.rows es)

theorem WrittenItems.grow (h : WrittenItems r t id es) (big : Extends t u) :
    WrittenItems r u id es := by
  obtain ⟨v,get,read⟩ := h
  exact ⟨v,big.bundles get,read.grow big⟩

theorem WrittenItems.seal (h : WrittenItems (protect r (.items id)) t id es)
    (fresh : ¬r (.items id)) : Saved r t (.bundle id) (.rows es) := by
  obtain ⟨v,get,read⟩ := h
  intro u hold
  exact .bundle (hold.bundles get fresh) (read.close hold)

theorem items_snoc {ns : List raw.Node} (h : Reads t (.nodes ns) (.rows es))
    {n : raw.Node} (node : Reads t (.node n) (.term e)) :
    Reads t (.nodes (ns ++ [n])) (.rows (es ++ [e])) := by
  induction es generalizing ns with
  | nil =>
    cases h
    exact .rows_cons node .rows_nil
  | cons pair es ih =>
    cases h with
    | rows_cons val tail => exact .rows_cons val (ih tail)

theorem items_equal {ns : List raw.Node} (h : Reads t (.nodes ns) (.rows es)) :
    ns.length = es.length := by
  induction es generalizing ns with
  | nil => cases h; rfl
  | cons pair es ih =>
    cases h with
    | rows_cons val tail => exact congrArg Nat.succ (ih tail)

def extraItems (m : Parser) (room : m.tree.bundles.val.length < Usize.max) : Parser :=
  {m with tree := {m.tree with bundles := snoc m.tree.bundles (alloc.vec.Vec.new raw.Node) room}}

theorem openItems (h : Live w r p m) (room : m.tree.bundles.val.length < Usize.max) :
    let i := fresh m.tree.bundles
    let mask := protect r (.items i)
    let q := extraItems m room
    Live w mask p q ∧ Base m q ∧ ¬ existsAt m.tree (.items i) ∧
      WrittenItems mask q.tree i [] ∧ bill q p = bill m p+1 := by
  dsimp only
  have grow : Extends m.tree (extraItems m room).tree :=
    ⟨fun _ _ h => h,fun _ _ h => earlier h _ room,fun _ _ h => h,fun _ _ h => h,
      fun _ _ h => h,fun _ _ h => h⟩
  have fresh' : ¬ existsAt m.tree (.items (fresh m.tree.bundles)) := by simp [existsAt,index]
  refine ⟨?_,⟨grow,fun _ _ h => h,fun _ _ h => h⟩,fresh',?_,?_⟩
  · apply remask h fresh' grow rfl
    · simp [extraItems,existsAt,index,list]
    intro k now
    cases k <;> simp [extraItems,existsAt,list] at * <;> omega
  · exact ⟨_,newest m.tree.bundles _ room,fun _ _ => .rows_nil⟩
  simp [extraItems,bill,list];omega

theorem write_bundle_base {v : Vec raw.Node}
    (earlier : Base m q) (fresh : ¬existsAt m.tree (.items id)) :
    Base m {q with tree := {q.tree with bundles := write q.tree.bundles id v}} := by
  refine ⟨{earlier.toExtends with bundles := ?_},earlier.tables,earlier.families⟩
  intro i x prev
  have bound := (List.getElem?_eq_some_iff.mp prev).choose
  change ¬ id.val < m.tree.bundles.val.length at fresh
  change (write _ _ _).val[i]? = some x
  rw [write_val,List.getElem?_set_ne (by omega)]
  exact earlier.bundles prev

theorem write_bundle_holds {v : Vec raw.Node} (open' : r (.items id)) :
    Holds t r {t with bundles := write t.bundles id v} := by
  refine ⟨fun _ _ h => h,?_,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h⟩
  intro i x prev free
  have ne : id.val ≠ i.val := by
    intro eq
    have same : id = i := by simpa [eqval] using eq
    exact free (same ▸ open')
  simp [write_val,List.getElem?_set_ne ne,prev]

theorem extendItems {n : raw.Node}
    (live : Live w r p q) (base : Base m q) (fresh : ¬existsAt m.tree (.items id))
    (open' : r (.items id)) (old : WrittenItems r q.tree id es)
    (room : amounts es < Usize.max)
    (node : Saved r q.tree (.node n) (.term e)) :
    ∃ t, raw.Tree.put q.tree id n = .ok t ∧
      Live w r p {q with tree := t} ∧ Holds q.tree r t ∧ Base m {q with tree := t} ∧
      WrittenItems r t id (es ++ [e]) ∧ bill {q with tree := t} p = bill q p ∧
      t.nodes = q.tree.nodes := by
  obtain ⟨v,get,read⟩ := old
  have count : v.val.length < Usize.max := by rw [items_equal read.read];exact (itemCount _).trans_lt room
  let change := snoc v (n : raw.Node) count
  let t' := {q.tree with bundles := write q.tree.bundles id change}
  have hold : Holds q.tree r t' := write_bundle_holds open'
  refine ⟨t',Arena.put get n count,live.transport hold (.refl _ _) rfl ?_,hold,
    write_bundle_base base fresh,⟨change,?_,?_⟩,?_,rfl⟩
  · intro k active
    have ok := live.ownedSlots k active
    cases k <;> simp [t',existsAt,write_val] at ok ⊢ <;> exact ok
  · have := (List.getElem?_eq_some_iff.mp get).choose
    simp [t',write_val,this]
  · intro u other
    rw [show change.val = _ from list _ _ _]
    exact items_snoc (read.after hold other) (node.after hold other)
  simp [bill,t',write_val]

end

/-! A row separator either ends the bundle or schedules exactly one more slot. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {xs : List Action}

def oneOrMany : Lines → LineMode
  | .One => .one
  | .Many => .several

variable {id : raw.Bundle} {lines : Lines}

abbrev slotFrame (id : raw.Bundle) (lines : Lines) := Action.Expr (.List id lines)
abbrev moreFrame (id : raw.Bundle) (lines : Lines) := Action.Expr (.More id lines)

structure MoreStep (w : SourceFile) (m : Parser) (t : raw.Tree) (p : Point)
    (id : raw.Bundle) (lines : Lines) : Prop where
  live : m.input.stopped = false
  put : ∃ n, Parser.last m = .ok n ∧ raw.Tree.put m.tree id n = .ok t
  cursor : Cursor w p m.input

def KeepsGoing (w : SourceFile) (p a : Point) (more : Bool) :=
  more = true → p.index < a.index ∨ available w p

def SlotMove (w : SourceFile) (r : Mask) (m : Parser) (t : raw.Tree) (p : Point)
    (id : raw.Bundle) (lines : Lines) (xs : List Action) :=
  ∃ (a : Point) (z : Reader) (more : Bool), Read w (nextSlot w.s (oneOrMany lines)) p a more ∧
    At w r t a z ∧ Ends p a ∧ KeepsGoing w p a more ∧
    Steps w.text m (moreFrame id lines :: xs) {m with input := z,tree := t}
      (if more then slotFrame id lines :: xs else xs)

theorem MoreStep.done (h : MoreStep w m t p id lines)
    (act : ∀ s, Parser.more {m with stack := s} id lines =
      .ok {m with stack := s,input := v,tree := t}) :
    Steps w.text m (moreFrame id lines :: xs) {m with input := v,tree := t} xs :=
  Steps.keep h.live fun s _ => act s

theorem MoreStep.again (h : MoreStep w m t p id lines) (space : xs.length < Usize.max)
    (act : ∀ s, Parser.more {m with stack := s} id lines =
      Parser.expression {m with stack := s,input := v,tree := t} (.List id lines)) :
    Steps w.text m (moreFrame id lines :: xs) {m with input := v,tree := t}
      (slotFrame id lines :: xs) := by
  apply Steps.single h.live
  intro s stack
  obtain ⟨u,put,ok⟩ := Machine.push stack (slotFrame id lines) space
  refine ⟨u,ok,?_⟩
  change Parser.more _ _ _ = _
  rw [act]
  simp [Parser.expression,put]

end

/-! The only caller storage changed by a list frame is its designated output bundle. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v z : Reader}

variable {m q y : Parser} {b : Point} {e : Term}

abbrev onlySlot (key : Slot) : Mask := (· = key)

structure Apart (key : Slot) (m q : Parser) : Prop extends Holds m.tree (onlySlot key) q.tree where
  tables : Includes m.declarations.tables q.declarations.tables
  families : Includes m.declarations.families q.declarations.families

variable {key : Slot} {id : raw.Bundle} {es : List Term}

theorem Base.apart (h : Base m q) (key : Slot) : Apart key m q :=
  ⟨supports h.toExtends _,h.tables,h.families⟩

theorem Apart.trans (h : Apart key m q) (g : Apart key q y) : Apart key m y :=
  ⟨h.toHolds.keep (fun _ _ x => x) g.toHolds,fun _ _ x => g.tables (h.tables x),
    fun _ _ x => g.families (h.families x)⟩

theorem fullVector {α : Type} {v u : Vec α}
    (h : ∀ ⦃i : Usize⦄ ⦃x⦄, v.val[i.val]? = some x → u.val[i.val]? = some x) :
    Includes v u := by
  intro j x prev
  let i := Usize.ofNatCore j (by
    have lt := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp prev).choose v.property
    simp [Usize.max,Usize.numBits] at lt ⊢;omega)
  have eq : i.val = j := by simp [i]
  simpa only [eq] using h (i := i) (x := x) (by rwa [eq])

theorem Apart.restore (h : Apart key q y)
    (base : Base m q) (fresh : ¬existsAt m.tree key) : Base m y := by
  have within : Holds m.tree (fun _ => False) y.tree := by
    apply (supports base.toExtends _).keep _ h.toHolds
    rintro z ok same
    change z = key at same
    exact fresh (same ▸ ok)
  exact ⟨⟨within.nodes,
      fullVector (fun _ _ g => within.bundles g (fun b => b)),
      fullVector (fun _ _ g => within.links g (fun b => b)),
      fullVector (fun _ _ g => within.bodies g (fun b => b)),
      fullVector (fun _ _ g => within.patterns g (fun b => b)),
      fullVector (fun _ _ g => within.groups g (fun b => b))⟩,
      fun _ _ x => h.tables (base.tables x),fun _ _ x => h.families (base.families x)⟩

theorem putItem {n : raw.Node} (live : Live w r p q) (writable : r (.items id))
    (old : WrittenItems r q.tree id es) (room : amounts es < Usize.max)
    (node : Saved r q.tree (.node n) (.term e)) :
    ∃ t, raw.Tree.put q.tree id n = .ok t ∧
      Live w r p {q with tree := t} ∧ Apart (.items id) q {q with tree := t} ∧
      WrittenItems r t id (es ++ [e]) ∧ bill {q with tree := t} p = bill q p := by
  let before := {q with tree := {q.tree with bundles := alloc.vec.Vec.new (Vec raw.Node)}}
  have base : Base before q := by
    refine ⟨{(Extends.refl q.tree) with bundles := ?_},fun _ _ x => x,fun _ _ x => x⟩
    intro i v h
    simp [before,alloc.vec.Vec.new] at h
  have fresh : ¬ existsAt before.tree (.items id) := by simp [before,existsAt,alloc.vec.Vec.new]
  obtain ⟨t,put,after,_,_,ready,price,_⟩ := extendItems live base fresh writable old room node
  refine ⟨t,put,after,?_,ready,price⟩
  obtain ⟨v,get,read⟩ := old
  have size : v.val.length < Usize.max := by rw [items_equal read.read];exact (itemCount _).trans_lt room
  rw [Arena.put get n size] at put
  simp at put
  subst t
  exact ⟨write_bundle_holds rfl,fun _ _ x => x,fun _ _ x => x⟩

end

/-! A completed list preserves all caller storage except its output. A repeated list requires strict source progress. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

variable {rest : List Term} {id : raw.Bundle} {lines : Lines} {es : List Term}

structure Returned (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Bundle)
    (prior : List Term) (q : Parser) (a : Point) (es : List Term) : Prop
    extends Live w r a q where
  toApart : Apart (.items id) m q
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting
  productive : Productive w p a
  written : WrittenItems r q.tree id (prior ++ es)
  paid : Paid m p q a 96 (amounts es + bonus p a 192)

def SlotLists (w : SourceFile) (i : Nat) :=
  ∀ ⦃r : Mask⦄ ⦃p m xs id lines es⦄, i ≤ positionOf p → Live w r p m → r (.items id) →
    WrittenItems r m.tree id es → Allows w m p xs (amounts es+96) →
    Runs w m p (slotFrame id lines::xs) (part (.slots (oneOrMany lines))) xs
      (Returned w r m p id es)

theorem Returned.forward (h : Returned w r m p id es q a rest) :
    positionOf p ≤ positionOf a :=
  Nat.add_le_add h.progress h.filled

theorem Returned.restore (h : Returned w r q p id es y a rest) (base : Base m q)
    (fresh : ¬existsAt m.tree (.items id)) : Trip w r m p y a :=
  ⟨h.toLive,h.toApart.restore base fresh,h.progress,h.filled,h.opensBack,h.depthBack⟩

theorem amounts_append (es xs : List Term) : amounts (es ++ xs) = amounts es + amounts xs := by
  simp [totalAmount]

theorem amounts_cons (e : Term) (es : List Term) : amounts (e::es) = amount e + amounts es := by
  simp [totalAmount]

theorem amounts_one (e : Term) : amounts [e] = amount e := by simp [totalAmount]

theorem slotProgress (got : Finished w r m p 64 336 q a e)
    (stop : Ends a b) (go : KeepsGoing w a b true) :
    positionOf p < positionOf b := by
  have next : positionOf a ≤ positionOf b := Nat.add_le_add stop.progress stop.filled
  have strict : p.index < b.index → positionOf p < positionOf b := by
    intro inc
    exact Nat.add_lt_add_of_lt_of_le inc (got.filled.trans stop.filled)
  rcases go rfl with inc|valid
  · exact strict (got.progress.trans_lt inc)
  rcases Nat.lt_or_eq_of_le got.progress with inc|same
  · exact strict (inc.trans_le stop.progress)
  exact (got.advanceOn (by unfold available at *;rwa [same])).trans_le next

theorem finishedSlot (got : Finished w r m p 64 336 q a e)
    (ready : Live w r b y) (moved : Apart (.items id) q y) (end' : Ends a b)
    (price : bill y b ≤ bill q a + 1) (done : WrittenItems r y.tree id (es++[e])) :
    Returned w r m p id es y b [e] := by
  have next : positionOf a ≤ positionOf b := Nat.add_le_add end'.progress end'.filled
  have total : positionOf p ≤ positionOf a := got.forward
  refine ⟨ready,(got.toBase.apart _).trans moved,got.progress.trans end'.progress,
    got.filled.trans end'.filled,end'.opens.trans got.opensBack,end'.level.trans got.depthBack,
    fun valid => (got.advanceOn valid).trans_le next,done,?_⟩
  have previous := got.paid
  rw [amounts_one]
  unfold Paid bonus at *
  split_ifs at * <;> omega

end

end RustM3.Driver
