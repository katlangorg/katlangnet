import Proofs.Driver.NewNames
import Proofs.Fragment.FirstGroup
import Proofs.Driver.ScopeBudget

/-! A declaration table records every prior property and family by spelling. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {a : Point}

variable {x : Pat} {i j : Nat}

abbrev ByName := Word → Option raw.Group

def slotFor (props : List Word) (groups : ByName) (word : Word) : Symbol :=
  ⟨decide (word ∈ props),groups word⟩

/-- All occupied slots are reachable by spelling. Registering a clause
can temporarily create an empty slot until its head is complete. -/
structure Directory (st : Table) (ns props : List Word) (groups : ByName) : Prop where
  named : Named st.names ns
  entries : st.symbols.val = ns.map (slotFor props groups)
  known : ∀ word, word ∈ props ∨ groups word ≠ none → word ∈ ns

def Registry (st : Table) (props : List Word) (groups : ByName) (limit : Nat) : Prop :=
  ∃ ns, Directory st ns props groups ∧ ns.length ≤ limit

variable {st : Table} {ns props : List Word} {word : Word} {groups : ByName} {slot : Usize}
  {limit : Nat}

theorem firstTable : Registry Machine.table [] (fun _ => none) 0 :=
  ⟨[],⟨namedEmpty,rfl,by simp⟩,le_rfl⟩

theorem Registry.enlarge (h : Registry st props groups i) (le : i ≤ j) :
    Registry st props groups j := by
  obtain ⟨xs,key,size⟩ := h
  exact ⟨xs,key,size.trans le⟩

theorem Directory.missing (h : Directory st ns props groups) (absent : word ∉ ns) :
    slotFor props groups word = Fragment.reservedSlot := by
  have n : word ∉ props := fun found => absent (h.known word (.inl found))
  have g : groups word = none := by
    by_contra x
    exact absent (h.known word (.inr x))
  simp [slotFor,n,g,Fragment.reservedSlot]

theorem entryAt (h : Directory st ns props groups) (pos : ns[slot.val]? = some word) :
    st.symbols.val[slot.val]? = some (slotFor props groups word) := by
  rw [h.entries,List.getElem?_map,pos,Option.map_some]

theorem indexAfter (ns : List Word) (word : Word) :
    (introduce ns word)[ns.idxOf word]? = some word := by
  unfold introduce
  split
  next mem => exact List.getElem?_eq_some_iff.mpr ⟨_,List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)⟩
  next miss => rw [List.idxOf_eq_length miss,List.getElem?_append_right le_rfl];simp

end

/-! Only the slot for the written name is modified. -/

section

variable {x : Pat} {j : Nat}

variable {st : Table} {ns props : List Word} {word : Word} {groups : ByName} {slot : Usize}

def placed (groups : ByName) (word : Word) (id : raw.Group) : ByName :=
  fun x => if x = word then some id else groups x

theorem Directory.recorded (h : Directory st ns props groups)
    (pos : ns[slot.val]? = some word) {more : List Word} {after : ByName}
    (other : ∀ x, x ≠ word → slotFor props groups x = slotFor more after x)
    (support : ∀ x, x ∈ more ∨ after x ≠ none → x = word ∨ x ∈ props ∨ groups x ≠ none) :
    Directory (Fragment.setSym st slot (slotFor more after word)) ns more after := by
  refine ⟨h.named,?_,?_⟩
  · simp only [Fragment.setSym,write_val,h.entries]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    by_cases same : slot.val = j
    · subst j
      obtain ⟨lt,at'⟩ := List.getElem?_eq_some_iff.mp pos
      simp [lt,at']
    rw [ite_eq_right same,List.getElem?_map,List.getElem?_map]
    cases get : ns[j]? with
    | none => rfl
    | some x =>
      have ne : x ≠ word := by
        intro eq
        subst x
        apply same
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp pos).choose
          h.named.unique).mp (pos.trans get.symm)
      simp [other x ne]
  intro x known
  rcases support x known with rfl | earlier
  · exact List.mem_of_getElem? pos
  exact h.known x earlier

theorem Directory.property (h : Directory st ns props groups)
    (pos : ns[slot.val]? = some word) :
    Directory (Fragment.setSym st slot {slotFor props groups word with property := true})
      ns (props ++ [word]) groups := by
  have eq : {slotFor props groups word with property := true} = slotFor (props ++ [word]) groups word := by
    simp [slotFor]
  rw [eq]
  apply h.recorded pos
  · intro x ne;simp [slotFor,ne]
  intro x known
  simp at known
  exact or_assoc.mp ((or_congr (or_comm) Iff.rfl).mp known)

theorem Directory.family (h : Directory st ns props groups)
    (pos : ns[slot.val]? = some word) (id : raw.Group) :
    Directory (Fragment.setSym st slot {slotFor props groups word with group := some id})
      ns props (placed groups word id) := by
  have eq : {slotFor props groups word with group := some id} = slotFor props (placed groups word id) word := by
    simp [slotFor,placed]
  rw [eq]
  apply h.recorded pos
  · intro x ne;simp [slotFor,placed,ne]
  intro x known
  by_cases same : x = word
  · exact .inl same
  exact .inr (by simpa [placed,same] using known)

end

/-! The symbol lookup consumes the actual source spelling and preserves encounter order. -/

section

variable {w : SourceFile} {a : Point}

variable {x : Pat}

variable {st st' : Table} {ns props : List Word} {groups : ByName} {d : Declarations}
  {idx slot : Usize}

variable {locId : source.Span}

/-- Interning preserves the declarations already entered and makes the chosen
slot address available, including for a name already used in another role. -/
theorem Directory.intern (h : Directory st ns props groups)
    (get : d.tables.val[idx.val]? = some st)
    (ordered : locId.start.val ≤ locId.end.val)
    (cap : locId.end.val ≤ w.text.val.length)
    (room : ns.length < Usize.max) :
    ∃ k slot st', catalog.Key.name w.text locId = .ok k ∧
        Declarations.symbol d idx k = .ok (slot,Fragment.changed d idx st') ∧
        Directory st' (introduce ns (w.s.spelling locId)) props groups ∧
        st'.order = st.order ∧
        (introduce ns (w.s.spelling locId))[slot.val]? = some (w.s.spelling locId) := by
  obtain ⟨k,id,c,key,run,pos,ok⟩ := h.named.register w ordered cap room
  have known : ∀ x, x ∈ props ∨ groups x ≠ none → x ∈ introduce ns (w.s.spelling locId) := by
    intro x prior
    have := h.known x prior
    unfold introduce;split
    · exact this
    exact List.mem_append_left _ this
  have hit := indexAfter ns (w.s.spelling locId)
  rw [←pos] at hit
  by_cases present : w.s.spelling locId ∈ ns
  · refine ⟨k,id,{st with names := c},key,?_,⟨ok,?_,known⟩,rfl,hit⟩
    · simp [Declarations.symbol,Fragment.writable get,run,present]
    simpa [introduce,present] using h.entries
  have fits : st.symbols.val.length < Usize.max := by simpa [h.entries]
  let entries := Arena.snoc st.symbols Fragment.reservedSlot fits
  refine ⟨k,id,{st with names := c, symbols := entries},key,?_,⟨ok,?_,known⟩,rfl,hit⟩
  · simp [Declarations.symbol,Fragment.writable get,run,present,Fragment.reservedSlot,
      entries,Arena.append _ _ fits]
  simp [entries,Arena.list,h.entries,introduce,present,h.missing present]

end

/-! Table writes leave every other active component unchanged. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {x : Pat} {j : Nat}

variable {st : Table} {groups : ByName} {d : Declarations} {idx : Usize}

variable {d' d'' : Declarations} {m q : Parser}

/-- A table write leaves earlier tables, every family and both serials untouched. -/
structure TableWrite (d : Declarations) (idx : Usize) (d' : Declarations) : Prop where
  size : d'.tables.val.length = d.tables.val.length
  same : ∀ ⦃j x⦄, idx.val ≠ j → d.tables.val[j]? = some x → d'.tables.val[j]? = some x
  families : d'.families = d.families
  holes : d'.holes = d.holes
  assignments : d'.assignments = d.assignments

theorem TableWrite.refl (d : Declarations) (idx : Usize) : TableWrite d idx d :=
  ⟨rfl,fun _ _ _ a => a,rfl,rfl,rfl⟩

theorem TableWrite.trans (h : TableWrite d idx d') (g : TableWrite d' idx d'') :
    TableWrite d idx d'' :=
  ⟨g.size.trans h.size,fun _ _ ne eq => g.same ne (h.same ne eq),g.families.trans h.families,
    g.holes.trans h.holes,g.assignments.trans h.assignments⟩

theorem writeTable (d : Declarations) (idx : Usize) (st : Table) :
    TableWrite d idx (Fragment.changed d idx st) := by
  refine ⟨by simp [Fragment.changed,write_val],?_,rfl,rfl,rfl⟩
  intro j x ne eq
  simp [Fragment.changed,write_val,ne,eq]

theorem tableAt (get : d.tables.val[idx.val]? = some st) (t : Table) :
    (Fragment.changed d idx t).tables.val[idx.val]? = some t := by
  have inside := (List.getElem?_eq_some_iff.mp get).choose
  simp [Fragment.changed,write_val,inside]

theorem TableWrite.live (h : TableWrite m.declarations idx d) (live : Live w r p m) :
    Live w r p {m with declarations := d} := by
  refine ⟨live.toAt,live.numbers,?_,?_,?_,?_,live.ownedSlots⟩
  · rw [h.holes,live.holes]
  · rw [h.assignments,live.assignments]
  · rw [h.families,live.groups]
  unfold Certified
  rw [h.families]
  exact live.cert

theorem TableWrite.base (h : TableWrite q.declarations idx d) (g : Base m q)
    (fresh : m.declarations.tables.val.length ≤ idx.val) :
    Base m {q with declarations := d} := by
  refine ⟨g.toExtends,?_,?_⟩
  · intro j x hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    exact h.same (by omega) (g.tables hit)
  change Includes m.declarations.families d.families
  rw [h.families];exact g.families

theorem TableWrite.cost (h : TableWrite m.declarations idx d) (p : Point) :
    bill {m with declarations := d} p = bill m p := by simp [bill,h.size]

end

/-! Registration of both a property and a pending clause, before its body. -/

section

variable {w : SourceFile} {t : raw.Tree} {a : Point}

variable {st st' : Table} {ns props : List Word} {word : Word} {groups : ByName}
  {d : Declarations} {idx slot : Usize} {limit : Nat}

variable {locId : source.Span}

/-- A clause has a stable address in this scope throughout the parsing
of its parameters. The family is created only after the head check. -/
def SlotAddress (st : Table) (props : List Word) (groups : ByName)
    (limit : Nat) (slot : Usize) (word : Word) : Prop :=
  ∃ ns, Directory st ns props groups ∧ ns.length ≤ limit ∧ ns[slot.val]? = some word

structure CheckedSlot (w : SourceFile) (d : Declarations) (idx : Usize)
    (st : Table) (props : List Word) (groups : ByName) (limit : Nat)
    (locId : source.Span) (k : catalog.Key) (slot : Usize) (d' : Declarations)
    (back : Symbol → Declarations) : Prop where
  key : catalog.Key.name w.text locId = .ok k
  run : Declarations.symbol d idx k = .ok (slot,d')
  get : Declarations.slot d' idx slot = .ok (slotFor props groups (w.s.spelling locId),back)
  touched : ∀ sym, TableWrite d idx (back sym)
  ignored : ∃ t, (back (slotFor props groups (w.s.spelling locId))).tables.val[idx.val]? = some t ∧
    SlotAddress t props groups (limit+1) slot (w.s.spelling locId) ∧ t.order = st.order
  published : ∃ t, (back {slotFor props groups (w.s.spelling locId) with property := true}).tables.val[idx.val]? = some t ∧
    Registry t (props ++ [w.s.spelling locId]) groups (limit+1) ∧ t.order = st.order

theorem lookupSlot (h : Registry st props groups limit)
    (get : d.tables.val[idx.val]? = some st)
    (ordered : locId.start.val ≤ locId.end.val)
    (cap : locId.end.val ≤ w.text.val.length)
    (room : limit < Usize.max) :
    ∃ k slot d' back, CheckedSlot w d idx st props groups limit locId k slot d' back := by
  obtain ⟨ns,t,size⟩ := h
  obtain ⟨k,id,st',key,run,ok,order,pos⟩ := t.intern get ordered cap (size.trans_lt room)
  have at' := tableAt get st'
  have read := entryAt ok pos
  have length : (introduce ns (w.s.spelling locId)).length ≤ limit+1 := by
    unfold introduce;split
    · omega
    simp [size]
  refine ⟨k,id,_,_,key,run,Fragment.lookupSymbol at' read,
    fun _ => (writeTable _ _ _).trans (writeTable _ _ _),?_,?_⟩
  · refine ⟨_,tableAt at' _,⟨_,?_,length,pos⟩,order⟩
    refine ⟨ok.named,?_,ok.known⟩
    simp only [Fragment.setSym,write_val]
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
    rw [←eq,List.set_getElem_self]
    exact ok.entries
  exact ⟨_,tableAt at' _,⟨_,ok.property pos,length⟩,order⟩

end

end RustM3.Driver
