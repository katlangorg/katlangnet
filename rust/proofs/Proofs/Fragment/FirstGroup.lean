import Proofs.Fragment.PatternChecks

/-! Declaration state. The first name allocated in an empty scope has its own slot with no earlier family. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {i k : Nat}

open parser.declarations parser.declarations.groups

variable {d : Declarations} {idx slot : Usize} {t : Table} {sym : Symbol} {fam : Family}

def changed (d : Declarations) (idx : Usize) (t : Table) :=
  {d with tables := write d.tables idx t}

theorem writable (get : d.tables.val[idx.val]? = some t) :
    Declarations.table_mut d idx = .ok (t,changed d idx) := by
  have location := update d.tables idx
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [Declarations.table_mut,lift,alloc.vec.Vec.deref_mut,location,get]
  rfl

def setSym (t : Table) (i : Usize) (x : Symbol) :=
  {t with symbols := write t.symbols i x}

theorem lookupSymbol (get : d.tables.val[idx.val]? = some t)
    (item : t.symbols.val[slot.val]? = some sym) :
    Declarations.slot d idx slot = .ok (sym,fun y => changed d idx (setSym t slot y)) := by
  have location := update t.symbols slot
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [Declarations.slot,writable get,lift,alloc.vec.Vec.deref_mut,location,item,setSym,write]

def setFamily (d : Declarations) (i : Usize) (f : Family) :=
  {d with families := write d.families i f}

theorem lookupFamily (get : d.families.val[idx.val]? = some fam) :
    Declarations.family_mut d idx = .ok (fam,setFamily d idx) := by
  have location := update d.families idx
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [Declarations.family_mut,lift,alloc.vec.Vec.deref_mut,location,get]
  rfl

theorem singleton (k : catalog.Key) :
    ∃ c, catalog.Catalog.intern Names.blank k = .ok ((0#usize,true),c) := by
  obtain ⟨i,f,c,used,_,stored,result⟩ := Names.intern Names.empty k (by
    have := RustM2.room;simp [Names.blank];omega)
  cases f with
  | false =>
    simp at result
    simp [result,Names.blank] at stored
  | true =>
    have zero : i = 0#usize := UScalar.eq_of_val_eq (by simp [Names.blank] at result;simpa using result.1)
    subst i
    exact ⟨_,used⟩

def reservedSlot : Symbol := ⟨false,none⟩

theorem allocate (get : d.tables.val[idx.val]? = some Machine.table) (k : catalog.Key) :
    ∃ a t, Declarations.symbol d idx k = .ok (0#usize,a) ∧
      a.tables.val[idx.val]? = some t ∧ t.symbols.val = [reservedSlot] ∧
      t.order.val = [] ∧ a.families = d.families ∧
      a.tables.val.length = d.tables.val.length := by
  obtain ⟨c,put⟩ := singleton k
  have inside := (List.getElem?_eq_some_iff.mp get).choose
  have room : Machine.table.symbols.val.length < Usize.max := by
    have := RustM2.room;simp [Machine.table];omega
  let t := {Machine.table with names := c, symbols := Arena.snoc Machine.table.symbols reservedSlot room}
  refine ⟨changed d idx t,t,?_,by simp [changed,write_val,inside],?_,rfl,rfl,by simp [changed,write_val]⟩
  · have eq : Machine.table.names = Names.blank := rfl
    simp [Declarations.symbol,writable get,eq,put,Arena.append _ _ room,t,reservedSlot]
  simp [t,Arena.list,Machine.table]

end

/-! The first root clause receives slot zero, with no pending declaration of that name. -/

section

variable {k : Nat}

open parser.declarations parser.declarations.groups

structure Vacant (d : Declarations) : Prop where
  tables : d.tables.val.length = 1
  families : d.families.val = []
  symbol : ∃ t, d.tables.val[0]? = some t ∧ t.symbols.val = [reservedSlot] ∧ t.order.val = []

theorem firstSlot {d : Declarations} (empty : d.tables.val[0]? = some Machine.table)
    (noneHere : d.families.val = []) (size : d.tables.val.length = 1) (k : catalog.Key) :
    ∃ a f, Declarations.symbol d 0#usize k = .ok (0#usize,a) ∧
      Declarations.slot a 0#usize 0#usize = .ok (reservedSlot,f) ∧
      Vacant (f reservedSlot) := by
  obtain ⟨a,t,get,pos,items,order,eq,h⟩ := allocate (idx := 0#usize) empty k
  have inside := (List.getElem?_eq_some_iff.mp pos).choose
  have first : t.symbols.val[(0#usize).val]? = some reservedSlot := by simp [items]
  refine ⟨a,_,get,lookupSymbol pos first,by simp [changed,write_val,h,size],?_,setSym t 0#usize reservedSlot,?_,?_,order⟩
  · exact (congrArg (fun v => v.val) eq).trans noneHere
  · simp [changed,write_val] at inside ⊢
    simp [inside]
  simp [setSym,write_val,items]

end

/-! A previously unoccupied slot allocates the first family and records declaration order. -/

section

variable {m : Parser}

open parser.declarations parser.declarations.groups

def noClauses : raw.Clauses :=
  ⟨alloc.vec.Vec.new _,.Conditional,none,false⟩

def blankFamily : Family := ⟨Names.blank,alloc.vec.Vec.new _,none,none⟩

def Ordered (d : Declarations) :=
  ∃ t, d.tables.val[0]? = some t ∧ t.order.val = [0#usize]

theorem freshFamily {start : HeadStart} (free : Vacant m.declarations)
    (table : start.table = 0#usize) (idx : start.slot = 0#usize) (public' : start.public = false)
    (empty : m.tree.groups.val = []) :
    ∃ d v, Parser.find_family m start =
      .ok (0#usize,{m with declarations := d,tree := {m.tree with groups := v}}) ∧
      v.val = [noClauses] ∧ d.families.val = [blankFamily] ∧ d.tables.val.length = 1 ∧ Ordered d := by
  obtain ⟨count,families,t,get,single,noneHere⟩ := free
  have huge := RustM2.room
  have inside := (List.getElem?_eq_some_iff.mp get).choose
  have vacant : t.symbols.val[(0#usize).val]? = some reservedSlot := by simp [single]
  have lookup := lookupSymbol (idx := 0#usize) get vacant
  let v := Arena.snoc m.tree.groups noClauses (by rw [empty];simp;omega)
  let fresh := setSym t 0#usize ⟨false,some 0#usize⟩
  let d := changed m.declarations 0#usize fresh
  have f : d.families.val = [] := families
  let later := {d with families := Arena.snoc d.families blankFamily (by rw [f];simp;omega)}
  have location : later.tables.val[(0#usize).val]? = some fresh := by
    simp [later,d,changed,write_val,inside]
  have space : fresh.order.val.length < Usize.max := by
    change t.order.val.length < Usize.max
    rw [noneHere];simp;omega
  let added := {fresh with order := Arena.snoc fresh.order 0#usize space}
  refine ⟨changed later 0#usize added,v,?_,by simp [v,Arena.list,empty],
    by simp [changed,later,Arena.list,f],by simp [changed,later,d,write_val,count],added,?_,?_⟩
  · have zero : alloc.vec.Vec.len m.tree.groups = 0#usize :=
      UScalar.eq_of_val_eq (by simp [empty])
    have add := Arena.append m.tree.groups noClauses (by rw [empty];simp;omega)
    have install := Arena.append d.families blankFamily (by rw [f];simp;omega)
    have build : Family.new = .ok blankFamily := by
      simp [Family.new,catalog.Catalog.new,blankFamily,Names.blank]
    simp only [Parser.find_family,table,idx,lookup,bind_ok,zero,public',build]
    change (do
      let g ← alloc.vec.Vec.push m.tree.groups noClauses
      let f' ← alloc.vec.Vec.push d.families blankFamily
      let (t',back) ← Declarations.table_mut {d with families := f'} 0#usize
      let o ← alloc.vec.Vec.push t'.order 0#usize
      .ok (0#usize,{m with tree := {m.tree with groups := g}, declarations := back {t' with order := o}})) = _
    rw [add]
    rw [install]
    simp only [bind_tc_ok]
    change (do
      let (t',back) ← Declarations.table_mut later 0#usize
      let o ← alloc.vec.Vec.push t'.order 0#usize
      .ok (0#usize,{m with tree := {m.tree with groups := v},declarations := back {t' with order := o}})) = _
    rw [writable location]
    simp [Arena.append _ _ space]
    rfl
  · simp [changed,write_val,later,d,inside]
  simp [added,Arena.list,fresh,setSym,noneHere]

end

end RustM3.Fragment
