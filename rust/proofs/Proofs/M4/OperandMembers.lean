import Proofs.M4.OperandFlow

/-! A declaration can reuse an existing output block, allocate a
fresh block or revise the group table. Only allocation adds a
bundle. It starts empty. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem declare {a b i x} (call : raw.Tree.declare a i x = .ok b) : Change a b := by
  rw [raw.Tree.declare] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Change.same rfl rfl rfl

theorem output_body {p q : Parser} {rows i}
    (call : declarations.Parser.output_body p rows = .ok (i,q)) :
    Moves p.tree p.stack p.result q.tree q.stack q.result := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨single,_,call⟩ := returned call
  cases single
  case' some =>
    obtain ⟨e,_,call⟩ := returned call
    cases k : e.form <;> rw [k] at call
    case Block =>
      cases Result.ok_injective call
      exact Moves.refl _ _ _
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact keep (allocate make) _ _

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Stays p.tree p.stack p.result (declarations.Parser.property p text scope spelling pub marker rows) := by
  intro q run start
  rw [declarations.Parser.property.eq_def] at run
  obtain ⟨⟨i,u⟩,make,run⟩ := returned run
  have mid := output_body make
  obtain ⟨⟨v,_⟩,adjust,run⟩ := returned run
  have same : v.tree = u.tree ∧ v.stack = u.stack ∧ v.result = u.result := by
    cases marker
    · cases Result.ok_injective adjust;exact ⟨rfl,rfl,rfl⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  have kept : Moves p.tree p.stack p.result v.tree v.stack v.result := by
    rw [same.1,same.2.1,same.2.2]
    exact mid
  exact (kept start).move (declare put)

theorem update_group {a id c back}
    (edit : groups.Tree.clauses_mut a id = .ok (c,back)) (next : raw.Clauses)
    : Change a (back next) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice id = .ok (a.groups.val[id.val]?,a.groups.slice.set_opt id) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at edit
  cases hit : a.groups.val[id.val]? with
  | none => simp [hit] at edit
  | some g =>
    rw [hit] at edit
    cases Result.ok_injective edit
    exact Change.same rfl rfl rfl

end RustM4.ParserRoom.Operands.Pass
