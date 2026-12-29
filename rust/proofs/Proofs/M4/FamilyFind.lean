import Proofs.M4.FamilyOwnership

/-! A head being finished has a scope below it. On either route
the pending clause receives a still active group. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

variable {p q : Parser} {h : groups.HeadStart} {g : raw.Group}

abbrev Checked (t : Units) (p : Parser) (xs : List Action) :=
  Account t p.tree p.declarations.tables.val xs

theorem find_family (ok : Checked t p xs) (own : h.table.val ∈ levels xs)
    (call : groups.Parser.find_family p h = .ok (g,q)) :
    q.stack = p.stack ∧ Checked t q xs ∧ g.val ∈ active q.declarations.tables.val xs := by
  rw [groups.Parser.find_family] at call
  obtain ⟨⟨sym,back⟩,atSlot,call⟩ := returned call
  simp only [Aeneas.Std.uncurry] at call
  cases eq : sym.group <;> rw [eq] at call
  · obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨tab,_⟩,lookup,call⟩ := returned call
    obtain ⟨_,add,call⟩ := returned call
    cases Result.ok_injective call
    have up := record (g := alloc.vec.Vec.len p.tree.groups) atSlot (by rfl) lookup add
    refine ⟨rfl,up.reserve own ok ?_⟩
    exact ok.written.newGroup rfl (Host.pushedAny push) rfl rfl rfl
  cases Result.ok_injective call
  have up := mark (y := sym) atSlot rfl
  refine ⟨rfl,up.move ok,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,own,?_⟩
  change _ ∈ order (back sym).tables.val h.table.val
  rw [up.same]
  exact selected atSlot ok.slots eq

theorem Account.before_scope {scope : ScopeState}
    (ok : Account t a ts (.Body (.Scope scope) :: xs)) :
    Scheduled t ts xs ∧ Contents t a (order ts scope.table.val ++ active ts xs) :=
  ⟨ok.tasks.2,ok.written⟩

theorem Account.skip (ok : Account t a ts (x :: xs)) (none : key x = []) : Account t a ts xs := by
  refine ⟨ok.slots,ok.tasks.2,?_⟩
  simpa only [active,levels,List.flatMap_cons,none,List.nil_append] using ok.written

end RustM4.ParserRoom.Registry
