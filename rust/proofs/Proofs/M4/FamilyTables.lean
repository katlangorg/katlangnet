import Proofs.M4.FamilyDirectory

/-! Follow both nested mutable slice reads used to install a group
or update a property bit. The name catalogue can change independently
of these permissions. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations (Symbol)

variable {d u : Declarations} {i j : Usize} {tab : Table} {x : Symbol}

theorem mutation {back} (call : Declarations.table_mut d i = .ok (tab,back)) :
    d.tables.val[i.val]? = some tab ∧ ∀ value, (back value).tables = write d.tables i value := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Table)
      d.tables.slice i = .ok (d.tables.val[i.val]?,d.tables.slice.set_opt i) := RustM3.update _ _
  simp only [Declarations.table_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : d.tables.val[i.val]? with
  | none => simp [hit] at call
  | some t =>
    rw [hit] at call
    cases Result.ok_injective call
    exact ⟨rfl,fun _ => rfl⟩

theorem slot {back} (call : Declarations.slot d i j = .ok (x,back)) :
    ∃ t, d.tables.val[i.val]? = some t ∧ t.symbols.val[j.val]? = some x ∧
      ∀ value, (back value).tables =
        write d.tables i {t with symbols := write t.symbols j value} := by
  rw [Declarations.slot] at call
  obtain ⟨⟨t,_⟩,get,call⟩ := returned call
  obtain ⟨table,replace⟩ := mutation get
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Symbol)
      t.symbols.slice j = .ok (t.symbols.val[j.val]?,t.symbols.slice.set_opt j) := RustM3.update _ _
  simp only [lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : t.symbols.val[j.val]? with
  | none => simp [hit] at call
  | some sym =>
    rw [hit] at call
    cases Result.ok_injective call
    exact ⟨t,table,hit,fun _ => replace _⟩

theorem replace_table {v : Table} (hit : d.tables.val[i.val]? = some tab)
    (eq : v.order = tab.order) (valid : Indexed tab → Indexed v) :
    Transfer d.tables.val (write d.tables i v).val := by
  refine ⟨by simp [write_val],fun ok => slot_update (P := Indexed) ok
    (valid (ok _ (List.mem_of_getElem? hit))),?_⟩
  intro k
  unfold order
  rw [write_val]
  by_cases same : i.val = k
  · subst k
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose,hit]
    simp [eq]
  rw [List.getElem?_set_ne same]

theorem symbol {key id} (call : Declarations.symbol d i key = .ok (id,u)) :
    Transfer d.tables.val u.tables.val := by
  rw [Declarations.symbol] at call
  obtain ⟨⟨t,_⟩,get,call⟩ := returned call
  obtain ⟨hit,replace⟩ := mutation get
  obtain ⟨⟨⟨_,fresh⟩,_⟩,_,call⟩ := returned call
  cases fresh
  · cases Result.ok_injective call
    rw [replace]
    exact replace_table hit rfl fun h => h
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  rw [replace]
  refine replace_table hit rfl ?_
  intro old y mem g group
  simp only [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with before | rfl
  · exact old _ before g group
  cases group

theorem mark {back} (call : Declarations.slot d i j = .ok (x,back))
    {y : Symbol} (keep : y.group = x.group) :
    Transfer d.tables.val (back y).tables.val := by
  obtain ⟨t,get,hit,replace⟩ := slot call
  rw [replace]
  refine replace_table get rfl ?_
  intro old
  exact slot_update (P := fun sym : Symbol => ∀ g, sym.group = some g → g ∈ t.order.val)
    old fun g h => old _ (List.mem_of_getElem? hit) g (keep.symm.trans h)

end RustM4.ParserRoom.Registry
