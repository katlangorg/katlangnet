import Proofs.Driver.OpenSlots

/-! The nested levels of one pattern head occupy a consecutive interval. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {t : raw.Tree} {p : Point} {v : Reader}

open Syntax

/-! A child list begins at the next unused level and claims only its own
descendants. Its siblings follow that interval. References never cross
heads. -/
mutual
  def sublevels : Pat → List (List Pat)
    | .seq ps _ | .list ps _ => ps :: restLevels ps
    | _ => []
  def restLevels : List Pat → List (List Pat)
    | [] => []
    | p::ps => sublevels p ++ restLevels ps
end

inductive Label (offset : Nat) : raw.Pattern → Pat → Prop where
  | bind {b : raw.Binding} : Label offset (.Bind b) (.bind b.name (Storage.binding b.binder))
  | hole {i : Usize} : Label offset (.Hole i) (.hole i.val)
  | number {i : lexer.NumberId} {neg s} : Label offset (.Number i neg s) (.num neg i.val s)
  | text {txt s} : Label offset (.Text txt s) (.string txt s)
  | boolean {b s} : Label offset (.Boolean b s) (.boolean b s)
  | seq {i : raw.Patterns} {ps s} : i.val = offset → Label offset (.Sequence i s) (.seq ps s)
  | list {i : raw.Patterns} {ps s} : i.val = offset → Label offset (.List i s) (.list ps s)

inductive Cells : Nat → List raw.Pattern → List Pat → Prop where
  | nil {i} : Cells i [] []
  | cons {i x xs y ys} : Label i x y → Cells (i+(sublevels y).length) xs ys →
    Cells i (x::xs) (y::ys)

def Levels (t : raw.Tree) (i : Nat) (ls : List (List Pat)) :=
  ∀ ⦃j : Nat⦄ ⦃ps⦄, ls[j]? = some ps →
    ∃ v, t.patterns.val[i+j]? = some v ∧ Cells (i+j+1) v.val ps

variable {i : Nat} {ps qs : List Pat} {rs ss : List raw.Pattern} {ls ks : List (List Pat)}

theorem rest_append (ps qs : List Pat) :
    restLevels (ps++qs) = restLevels ps ++ restLevels qs := by
  induction ps <;> simp [restLevels, *]

theorem flat_append (ps qs : List Pat) :
    flattened (ps++qs) = flattened ps ++ flattened qs := by
  induction ps <;> simp [flattened, *]

theorem Cells.length (h : Cells i rs ps) : rs.length = ps.length := by
  induction h <;> simp [*]

theorem Cells.append (h : Cells i rs ps) (k : Cells (i+(restLevels ps).length) ss qs) :
    Cells i (rs++ss) (ps++qs) := by
  induction h with
  | nil => simpa [restLevels] using k
  | cons head _ ih =>
    exact .cons head (ih (by simpa [restLevels,Nat.add_assoc] using k))

theorem Levels.nil (t i) : Levels t i [] := by intro j ps h;simp at h

theorem Levels.cons {v : Vec raw.Pattern} (at' : t.patterns.val[i]? = some v)
    (cells : Cells (i+1) v.val ps) (tail : Levels t (i+1) ls) :
    Levels t i (ps::ls) := by
  intro j zs here
  cases j with
  | zero =>
    simp at here
    exact ⟨v,at',here ▸ cells⟩
  | succ j =>
    rw [show i+(j+1) = i+1+j by omega]
    exact tail (j := j) here

theorem Levels.append (h : Levels t i ls) (k : Levels t (i+ls.length) ks) :
    Levels t i (ls++ks) := by
  intro j zs here
  by_cases lt : j < ls.length
  · rw [List.getElem?_append_left lt] at here
    exact h here
  rw [List.getElem?_append_right (by omega)] at here
  rw [show i+j = i+ls.length+(j-ls.length) by omega]
  exact k here

theorem Levels.left (h : Levels t i (ls++ks)) : Levels t i ls := by
  intro j zs here
  exact h ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).choose).trans here)

theorem Levels.right (h : Levels t i (ls++ks)) : Levels t (i+ls.length) ks := by
  intro j zs here
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact here

end

/-! Consecutive pattern levels decode to the written tree. The pattern arena is disjoint from all earlier heads. -/

section

variable {r : Mask} {t u : raw.Tree} {v : Reader}

variable {i : Nat} {ps : List Pat} {rs : List raw.Pattern} {ls : List (List Pat)}
  {id : raw.Patterns}

theorem Levels.unpack (h : Levels t id.val (ps::restLevels ps)) :
    ∃ v, t.patterns.val[id.val]? = some v ∧ Cells (id.val+1) v.val ps ∧
        Levels t (id.val+1) (restLevels ps) := by
  obtain ⟨v,get,seen⟩ := h (j := 0) rfl
  refine ⟨v,get,seen,?_⟩
  intro j xs current
  rw [show id.val+1+j = id.val+(j+1) by omega]
  exact h (j := j+1) current

mutual
  theorem Label.read {i : Nat} {x : raw.Pattern} {y : Pat}
      (label : Label i x y) (stored : Levels t i (sublevels y)) :
      Reads t (.pattern x) (.pattern y) := by
    cases y with
    | seq zs loc =>
      cases label with
      | seq eq =>
        subst i
        obtain ⟨v,get,cells,tail⟩ := Levels.unpack stored
        exact .seq_pattern (.level get (Cells.read cells tail))
    | list zs loc =>
      cases label with
      | list eq =>
        subst i
        obtain ⟨v,get,cells,tail⟩ := Levels.unpack stored
        exact .list_pattern (.level get (Cells.read cells tail))
    | _ => cases label;constructor
  theorem Cells.read {i : Nat} {rs : List raw.Pattern} {ps : List Pat} (cells : Cells i rs ps) (stored : Levels t i (restLevels ps)) :
      Reads t (.patterns rs) (.patterns ps) := by
    cases ps with
    | nil => cases cells;exact .patterns_nil
    | cons y ys =>
      cases cells with
      | cons val more => exact .patterns_cons (Label.read val (Levels.left stored)) (Cells.read more (Levels.right stored))
end

theorem Levels.read (h : Levels t id.val (ps::restLevels ps)) :
    Reads t (.level id) (.patterns ps) := by
  obtain ⟨v,get,cells,tail⟩ := h.unpack
  exact .level get (Cells.read cells tail)

theorem Levels.after (h : Levels t i ls) (b : Holds t r u)
    (earlier : ∀ j, r (.patterns j) → j.val < i) : Levels u i ls := by
  intro j ps here
  obtain ⟨v,prev,cells⟩ := h here
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp prev
  let k := Usize.ofNatCore (i+j) (by
    have := lt_of_lt_of_le lt t.patterns.property
    simp [Usize.max,Usize.numBits] at this ⊢;omega)
  have key : k.val = i+j := rfl
  exact ⟨v,b.patterns (i := k) prev (by intro used;have := earlier k used;omega),cells⟩

theorem Levels.saved (h : Levels t id.val (ps::restLevels ps))
    (earlier : ∀ j, r (.patterns j) → j.val < id.val) :
    Saved r t (.level id) (.patterns ps) :=
  fun _ b => (h.after b earlier).read

end

/-! Only the current pattern list may be changed. Child lists use fresh slots. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

open Arena

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern}

def longer (m : Parser) (room : m.tree.patterns.val.length < Usize.max) : Parser :=
  {m with tree := {m.tree with patterns := snoc m.tree.patterns (alloc.vec.Vec.new raw.Pattern) room}}

theorem startLevel (h : Live w r p m) (room : m.tree.patterns.val.length < Usize.max) :
    let i := fresh m.tree.patterns
    let mask := protect r (.patterns i)
    let q := longer m room
    Live w mask p q ∧ Base m q ∧ ¬ existsAt m.tree (.patterns i) ∧
      q.tree.patterns.val[i.val]? = some (alloc.vec.Vec.new raw.Pattern) ∧ bill q p = bill m p+1 := by
  dsimp only
  have grow : Extends m.tree (longer m room).tree :=
    ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,
      fun _ _ h => earlier h _ room,fun _ _ h => h⟩
  have fresh' : ¬ existsAt m.tree (.patterns (fresh m.tree.patterns)) := by simp [existsAt,index]
  refine ⟨?_,⟨grow,fun _ _ h => h,fun _ _ h => h⟩,fresh',newest _ _ room,?_⟩
  · apply remask h fresh' grow rfl
    · simp [longer,existsAt,index,list]
    intro k now
    cases k <;> simp [longer,existsAt,list] at * <;> omega
  simp [longer,bill,list];omega

def setLevel (t : raw.Tree) (id : raw.Patterns) (vs : Vec raw.Pattern) :=
  {t with patterns := write t.patterns id vs}

theorem setLevel_holds (active : r (.patterns id)) : Holds t r (setLevel t id vs) := by
  refine ⟨fun _ _ h => h,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h,?_,fun _ _ h _ => h⟩
  intro i x get free
  have ne : id.val ≠ i.val := by
    intro eq
    have same : id = i := by simpa [eqval] using eq
    exact free (same ▸ active)
  simp only [setLevel,write_val,List.getElem?_set_ne ne,get]

theorem setLevel_size (t : raw.Tree) (id : raw.Patterns) (vs : Vec raw.Pattern) :
    (setLevel t id vs).patterns.val.length = t.patterns.val.length := by
  simp [setLevel,write_val]

theorem changeLevel (h : Live w r p m) (active : r (.patterns id)) (vs : Vec raw.Pattern) :
    let q := {m with tree := setLevel m.tree id vs}
    Live w r p q ∧ Apart (.patterns id) m q ∧ bill q p = bill m p := by
  refine ⟨h.transport (setLevel_holds active) (.refl _ _) rfl ?_,
    ⟨setLevel_holds rfl,fun _ _ x => x,fun _ _ x => x⟩,?_⟩
  · intro k using'
    have := h.ownedSlots k using'
    cases k <;> first | exact this | unfold existsAt; rw [setLevel_size];exact this
  simp [bill,setLevel,write_val]

theorem changedLevel {ys : Vec raw.Pattern} (get : t.patterns.val[id.val]? = some vs) :
    (setLevel t id ys).patterns.val[id.val]? = some ys := by
  simp [setLevel,write_val,(List.getElem?_eq_some_iff.mp get).choose]

theorem Allows.levels {xs : List Action} {fee : Nat} (h : Allows w m p xs fee) (price : 0 < fee) :
    m.tree.patterns.val.length < Usize.max := by unfold Allows bill at h;omega

end

/-! Concatenate the exact lists of written patterns and all newly allocated child levels. -/

section

variable {u : raw.Tree} {a : Point} {v : Reader}

variable {m q y : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ps qs : List Pat}

/-- Parsing a nonempty prefix appends to the active level and owns exactly
the levels occupied by its freshly parsed subpatterns. -/
structure Batch (m : Parser) (id : raw.Patterns) (vs : Vec raw.Pattern)
    (q : Parser) (ps : List Pat) : Prop extends Apart (.patterns id) m q where
  level : ∃ v rs, q.tree.patterns.val[id.val]? = some v ∧ v.val = vs.val ++ rs ∧
    Cells m.tree.patterns.val.length rs ps
  size : q.tree.patterns.val.length = m.tree.patterns.val.length + (restLevels ps).length
  stored : Levels q.tree m.tree.patterns.val.length (restLevels ps)

theorem Batch.nil (h : m.tree.patterns.val[id.val]? = some vs) :
    Batch m id vs m [] :=
  ⟨(Base.refl _).apart _,⟨vs,[],h,by simp,.nil⟩,rfl,Levels.nil _ _⟩

theorem Batch.append {v : Vec raw.Pattern} (get : m.tree.patterns.val[id.val]? = some vs)
    (first : Batch m id vs q ps) (site : q.tree.patterns.val[id.val]? = some v)
    (next : Batch q id v y qs) : Batch m id vs y (ps++qs) := by
  have early : id.val < m.tree.patterns.val.length := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨other,rs,prev,eq,cells⟩ := first.level
  rw [site] at prev
  obtain rfl := Option.some.inj prev
  obtain ⟨u,ss,after,updated,more⟩ := next.level
  refine ⟨first.toApart.trans next.toApart,⟨u,rs++ss,after,?_,?_⟩,?_,?_⟩
  · rw [updated,eq,List.append_assoc]
  · rw [first.size] at more
    exact cells.append more
  · rw [next.size,first.size,rest_append,List.length_append,Nat.add_assoc]
  rw [rest_append]
  apply Levels.append (first.stored.after next.toHolds (by
    intro k distinct
    change Slot.patterns k = Slot.patterns id at distinct
    cases distinct;exact early))
  rw [←first.size]
  exact next.stored

theorem Batch.seal (h : Batch m id (alloc.vec.Vec.new raw.Pattern) q ps)
    (start : m.tree.patterns.val.length = id.val+1) :
    Levels q.tree id.val (ps::restLevels ps) := by
  obtain ⟨u,rs,site,eq,cells⟩ := h.level
  have nil : (alloc.vec.Vec.new raw.Pattern).val = [] := by simp [alloc.vec.Vec.new]
  rw [nil,List.nil_append] at eq
  apply Levels.cons site
  · rw [eq,←start];exact cells
  rw [←start]
  exact h.stored

theorem Batch.length (h : Batch m id vs q ps) {v : Vec raw.Pattern}
    (at' : q.tree.patterns.val[id.val]? = some v) : v.val.length = vs.val.length + ps.length := by
  obtain ⟨u,rs,get,eq,cells⟩ := h.level
  rw [at'] at get
  obtain rfl := Option.some.inj get
  rw [eq,List.length_append,cells.length]

end

/-! Append one pattern without changing any other active level. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {x : raw.Pattern} {z' : Pat}

theorem putPat (h : Live w r p q) (open' : r (.patterns id))
    (index : m.tree.patterns.val[id.val]? = some vs)
    (base : Base m q) (room : vs.val.length < Usize.max)
    (value : Label m.tree.patterns.val.length x z')
    (size : q.tree.patterns.val.length = m.tree.patterns.val.length + (sublevels z').length)
    (inner : Levels q.tree m.tree.patterns.val.length (sublevels z')) :
    ∃ t, raw.Tree.push_pattern q.tree id x = .ok t ∧
      Live w r p {q with tree := t} ∧ Batch m id vs {q with tree := t} [z'] ∧
      bill {q with tree := t} p = bill q p := by
  let v := Arena.snoc vs x room
  have pos := base.patterns index
  obtain ⟨after,apart,cost⟩ := changeLevel h open' v
  refine ⟨_,Arena.pushPattern pos x room,after,
    ⟨(base.apart _).trans apart,⟨v,[x],changedLevel pos,Arena.list _ _ room,.cons value .nil⟩,?_,?_⟩,cost⟩
  · simp [write_val,restLevels,size]
  simp only [restLevels,List.append_nil]
  apply inner.after apart.toHolds
  intro i eq
  change Slot.patterns i = Slot.patterns id at eq
  cases eq
  exact (List.getElem?_eq_some_iff.mp index).choose

theorem putLeaf (h : Live w r p m) (open' : r (.patterns id))
    (index : m.tree.patterns.val[id.val]? = some vs) (room : vs.val.length < Usize.max)
    (value : Label m.tree.patterns.val.length x z') (leaf : sublevels z' = []) :
    ∃ t, raw.Tree.push_pattern m.tree id x = .ok t ∧
      Live w r p {m with tree := t} ∧ Batch m id vs {m with tree := t} [z'] ∧
      bill {m with tree := t} p = bill m p :=
  putPat h open' index (Base.refl _) room value (by rw [leaf];rfl)
    (by rw [leaf];exact .nil _ _)

end

/-! Track exactly the newly appended interval while a complete head awaits signature checking. -/

section

variable {w : SourceFile} {r : Mask} {p : Point}

variable {m q y : Parser} {mask : Mask}

def writable (r : Mask) (m q : Parser) : Mask :=
  fun key => r key ∨ ∃ j, key = .patterns j ∧
    m.tree.patterns.val.length ≤ j.val ∧ j.val < q.tree.patterns.val.length

theorem Live.restrict (h : Live w r p m)
    (smaller : ∀ k, mask k → r k) : Live w mask p m :=
  h.transport (Holds.now _ _) (fun k _ used => smaller k used) rfl
    (fun k used => h.ownedSlots k (smaller k used))

theorem untouchedLevels (h : Live w r p q)
    (size : q.tree.patterns.val.length = m.tree.patterns.val.length) :
    Live w (writable r m q) p q := by
  apply h.restrict
  rintro k (ok|⟨j,_,le,lt⟩)
  · exact ok
  omega

theorem writable.step (h : Live w (writable (writable r m q) q y) p y) :
    Live w (writable r m y) p y := by
  apply h.restrict
  rintro k (old|⟨j,rfl,lo,hi⟩)
  · exact .inl (.inl old)
  by_cases earlier : j.val < q.tree.patterns.val.length
  · exact .inl (.inr ⟨j,rfl,lo,earlier⟩)
  exact .inr ⟨j,rfl,by omega,hi⟩

theorem writable.first
    (h : Live w (writable (protect r (.patterns (Arena.fresh m.tree.patterns))) q y) p y)
    (size : q.tree.patterns.val.length = m.tree.patterns.val.length+1) :
    Live w (writable r m y) p y := by
  apply h.restrict
  rintro k (old|⟨j,rfl,lo,hi⟩)
  · exact .inl (.inl old)
  by_cases here : j.val = m.tree.patterns.val.length
  · left;right
    rw [UScalar.eq_of_val_eq (here.trans (Arena.index m.tree.patterns).symm)]
  exact .inr ⟨j,rfl,by omega,hi⟩

theorem writable.single (h : Live w (protect r (.patterns (Arena.fresh m.tree.patterns))) p q)
    (size : q.tree.patterns.val.length = m.tree.patterns.val.length+1) :
    Live w (writable r m q) p q :=
  writable.first (q := q) (untouchedLevels h rfl) size

end

end RustM3.Driver
