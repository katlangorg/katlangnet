import Proofs.M4.FamilyTables
import Proofs.M4.FamilyInsert

/-! A freshly allocated family is inserted in a slot and in the
corresponding order. The intermediate table between these writes
does not satisfy the slot invariant. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations (Symbol)

variable {d u : Declarations} {i j : Usize} {x : Symbol} {g : raw.Group}

theorem selected {back} (call : Declarations.slot d i j = .ok (x,back))
    (ok : SortedSlots d.tables.val) (same : x.group = some g) :
    g.val ∈ order d.tables.val i.val := by
  obtain ⟨tab,hit,mem,_⟩ := slot call
  unfold order
  rw [hit]
  exact List.mem_map.mpr ⟨g,ok tab (List.mem_of_getElem? hit) x (List.mem_of_getElem? mem) g same,rfl⟩

theorem enter {t : Table} {v} (hit : d.tables.val[i.val]? = some t)
    (push : alloc.vec.Vec.push t.order g = .ok v) (y : Symbol) (reserve : y.group = some g) :
    Insert d.tables.val
      (write d.tables i {t with symbols := write t.symbols j y, order := v}).val i.val g.val := by
  refine ⟨by simp [write_val],?_,?_,?_⟩
  · intro ok
    apply slot_update (P := Indexed) ok
    have old := ok t (List.mem_of_getElem? hit)
    apply slot_update (P := fun s : Symbol => ∀ k, s.group = some k → k ∈ v.val)
    · intro s mem k assigned
      rw [Host.pushedAny push]
      exact List.mem_append_left _ (old s mem k assigned)
    intro k eq
    cases Option.some.inj (reserve.symm.trans eq)
    rw [Host.pushedAny push]
    exact List.mem_append_right _ (.head _)
  · unfold order
    rw [write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose,hit]
    simp [Host.pushedAny push]
  intro k ne
  unfold order
  rw [write_val,List.getElem?_set_ne ne]

theorem record {back tab set v} (call : Declarations.slot d i j = .ok (x,back))
    (change : u.tables = (back {x with group := some g}).tables)
    (lookup : Declarations.table_mut u i = .ok (tab,set))
    (push : alloc.vec.Vec.push tab.order g = .ok v) :
    Insert d.tables.val (set {tab with order := v}).tables.val i.val g.val := by
  obtain ⟨t,hit,_,put⟩ := slot call
  obtain ⟨after,replace⟩ := mutation lookup
  rw [change,put,write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at after
  cases Option.some.inj after
  rw [replace,change,put,write_val,write_val,List.set_set]
  have add := enter (j := j) hit push {x with group := some g} rfl
  rw [write_val] at add
  exact add

end RustM4.ParserRoom.Registry
