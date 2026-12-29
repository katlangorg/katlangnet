import Proofs.M4.ShellFlow

/-! A one-block output reuses a stored block. Any other output gets
its own scope. Both routes give a valid ordinary body, so appending a
property or a branch cannot target a reserved assignment holder. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

theorem output_body {p q : Parser} {rows i}
    (call : declarations.Parser.output_body p rows = .ok (i,q)) :
    Moves p.tree p.stack q.tree q.stack ∧ (State p.tree p.stack → Free q.tree i.val) := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨single,_,call⟩ := returned call
  cases single
  case' some =>
    obtain ⟨e,get,call⟩ := returned call
    cases k : e.form <;> rw [k] at call
    case Block =>
      cases Result.ok_injective call
      exact ⟨Moves.refl _ _,fun h => read_form get h.tree _ k⟩
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨(allocate make).step.moves _,fun h => (allocate make).free h.tree⟩

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Stays p.tree p.stack (declarations.Parser.property p text scope spelling pub marker rows) := by
  intro q run start
  rw [declarations.Parser.property.eq_def] at run
  obtain ⟨⟨i,u⟩,make,run⟩ := returned run
  obtain ⟨mid,fresh⟩ := output_body make
  obtain ⟨⟨v,_⟩,adjust,run⟩ := returned run
  have same : v.tree = u.tree ∧ v.stack = u.stack := by
    cases marker
    · cases Result.ok_injective adjust;exact ⟨rfl,rfl⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ⟨rfl,rfl⟩
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  have addr : Free v.tree i.val := by rw [same.1];exact fresh start
  have kept : Moves p.tree p.stack v.tree v.stack := by rw [same.1,same.2];exact mid
  have act := (placed put).pass rfl fun _ _ _ _ _ eq => by cases eq;exact addr
  exact kept.trans (act.moves _) start

theorem update_group {a id c back}
    (edit : groups.Tree.clauses_mut a id = .ok (c,back)) (next : raw.Clauses)
    (keep : ∀ arm ∈ next.branches.val, arm ∈ c.branches.val ∨ Free a arm.body.val) :
    Advance a (back next) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice id = .ok (a.groups.val[id.val]?,a.groups.slice.set_opt id) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at edit
  cases hit : a.groups.val[id.val]? with
  | none => simp [hit] at edit
  | some g =>
    rw [hit] at edit
    cases Result.ok_injective edit
    refine ⟨?_,fun _ h => h⟩
    rintro ⟨ok,n⟩
    refine ⟨⟨ok.unique,ok.inside,ok.empty,ok.props,ok.blocks,?_⟩,n⟩
    apply slot_update (P := fun f : raw.Clauses => ∀ arm ∈ f.branches.val, Free a arm.body.val)
      (i := id) (x := next) ok.arms
    intro arm mem
    exact (keep arm mem).elim (ok.arms _ (List.mem_of_getElem? hit) arm) (fun h => h)

theorem find_family (p : Parser) (start) :
    Stays p.tree p.stack (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨v,push,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    apply Advance.moves
    refine ⟨?_,fun _ h => h⟩
    rintro ⟨ok,n⟩
    refine ⟨⟨ok.unique,ok.inside,ok.empty,ok.props,ok.blocks,?_⟩,n⟩
    intro group mem
    change group ∈ v.val at mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with old | added
    · exact ok.arms group old
    cases List.mem_singleton.mp added
    simp [alloc.vec.Vec.new]
  cases Result.ok_injective run
  exact Moves.refl _ _

end RustM4.ParserRoom.Shells.Pass
