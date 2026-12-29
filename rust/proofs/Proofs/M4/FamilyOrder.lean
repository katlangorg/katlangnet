import Proofs.M4.FamilyComplete
import Proofs.M4.FamilyFind

/-! Completing a scope consumes its own ordered list. No group
from an enclosing scope may be completed in this loop. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations Access.Root RustM2

variable {d : Declarations} {scope : ScopeState} {i j : Usize}

private theorem table {v} (get : Declarations.table d i = .ok v) :
    d.tables.val[i.val]? = some v := by
  simp only [Declarations.table,fetch,deref_val,bind_ok] at get
  cases hit : d.tables.val[i.val]? with
  | none => simp [hit] at get
  | some tab =>
    rw [hit] at get
    cases Result.ok_injective get
    rfl

theorem ordered (get : groups.Declarations.ordered d scope i = .ok j) :
    let l := order d.tables.val scope.table.val
    l.drop i.val = j.val :: l.drop (core.num.Usize.saturating_add i 1#usize).val := by
  rw [groups.Declarations.ordered] at get
  obtain ⟨tab,lookup,get⟩ := returned get
  simp only [fetch,deref_val,bind_ok] at get
  cases hit : tab.order.val[i.val]? with
  | none => simp [hit] at get
  | some k =>
    rw [hit] at get
    cases Result.ok_injective get
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have step : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
      have room := lt.trans_le tab.order.property
      simpa using RustM3.add_val i 1#usize (by simp;omega)
    simp only [order,table lookup,step]
    rw [List.drop_eq_getElem_cons (by simpa using lt : i.val < (tab.order.val.map (fun x : raw.Group => x.val)).length)]
    simp [eq]

private abbrev Drains (t : Units) (a : raw.Tree) (d : Declarations) (s : Stack)
    (id n i : Usize) (m : Result Safe.Components) :=
  Returns (fun out => (order d.tables.val id.val).length = n.val →
    ∀ rest, Contents t a ((order d.tables.val id.val).drop i.val ++ rest) →
    (Safe.assembled out).stack = s ∧ (Safe.assembled out).declarations = d ∧
    Contents t (Safe.assembled out).tree rest) m

private theorem close_groups (text b id place items opens n) : ∀ r a v c s o index,
    Drains text a c s id n index
      (groups.Parser.complete_groups_loop r a v c s o b id place items opens n index) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b id place items opens n
    (motive := fun loop => ∀ r a v c s o index, Drains text a c s id n index (loop r a v c s o index))
  · frame_admissible
  intro loop ih r a v c s o index out run size rest ok
  dsimp only at run
  split at run
  case isFalse done =>
    cases Result.ok_injective run
    have ge : (order c.tables.val id.val).length ≤ index.val := by
      rw [size]
      exact Nat.le_of_not_gt (by simpa [UScalar.lt_equiv] using done)
    rw [List.drop_eq_nil_of_le ge,List.nil_append] at ok
    exact ⟨rfl,rfl,ok⟩
  obtain ⟨k,get,run⟩ := returned run
  obtain ⟨p,finish,run⟩ := returned run
  obtain ⟨u,put,run⟩ := returned run
  obtain ⟨next,add,run⟩ := returned run
  cases Result.ok_injective add
  have eq := ordered get
  dsimp only at eq
  rw [eq,List.cons_append] at ok
  obtain ⟨stack,tables,mid,done,free⟩ := complete_group ok finish
  have after := mid.publish put done free
  change p.declarations = c at tables
  obtain ⟨last,same,full⟩ := ih p.input u p.numbers p.declarations p.stack p.result _ out run
    (by rw [tables];exact size) rest (by rw [tables];exact after)
  exact ⟨last.trans stack,same.trans tables,full⟩

theorem complete_groups {t : Units} {p q : Parser}
    (ok : Before t p.tree p.declarations.tables.val p.stack (.Body (.Scope scope)))
    (run : groups.Parser.complete_groups p scope = .ok q) :
    State t q.tree q.declarations.tables.val q.stack := by
  obtain ⟨xs,prior,h⟩ := ok
  obtain ⟨tasks,ready⟩ := h.before_scope
  rw [groups.Parser.complete_groups] at run
  obtain ⟨tab,get,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨stack,tables,done⟩ := close_groups t _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
    (by simp [order,table get]) _ ready
  dsimp only [Safe.assembled] at stack tables done
  simp only [stack,tables]
  exact ⟨xs,prior,h.slots,tasks,done⟩

end RustM4.ParserRoom.Registry
