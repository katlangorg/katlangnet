import Proofs.M4.ExtentFlow
import Proofs.M4.ExtentCopy

/-! A property or branch adopts its sole block or allocates a
scope for the written rows. The singleton test itself supplies
the output address, including when there was no sole row. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open declarations

theorem finish {m : Result Parser} (call : m = .ok q) (ok : Idle a s)
    (tail : Stays a s m) : Active q := (tail _ call ok).active

theorem output_body {rows id} (call : declarations.Parser.output_body p rows = .ok (id,q)) :
    Stable p.tree q.tree ∧ q.stack = p.stack := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨o,check,call⟩ := returned call
  rw [raw.Tree.only] at check
  obtain ⟨_,read,_⟩ := returned check
  have good := (size read).1
  cases o
  case' some =>
    obtain ⟨e,_,call⟩ := returned call
    cases form : e.form <;> rw [form] at call
    case Block => cases Result.ok_injective call;exact ⟨Pays.refl _ _,rfl⟩
  all_goals
    obtain ⟨⟨_,_⟩,create,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨(scope create good).stable,rfl⟩

theorem property (p : Parser) (text owner spelling pub marker rows) :
    Stays p.tree p.stack (declarations.Parser.property p text owner spelling pub marker rows) := by
  intro q run prior
  rw [declarations.Parser.property.eq_def] at run
  obtain ⟨⟨_,u⟩,make,run⟩ := returned run
  obtain ⟨before,stack⟩ := output_body make
  obtain ⟨⟨v,_⟩,adjust,run⟩ := returned run
  have same : v.tree = u.tree ∧ v.stack = u.stack := by
    cases marker
    · cases Result.ok_injective adjust;exact ⟨rfl,rfl⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ⟨rfl,rfl⟩
  have ok : Idle v.tree v.stack := by rw [same.1,same.2,stack];exact prior.move before
  obtain ⟨_,write,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.move (declare write)

theorem group_update {id g back}
    (call : groups.Tree.clauses_mut a id = .ok (g,back)) (z) :
    Stable a (back z) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice id = .ok (a.groups.val[id.val]?,a.groups.slice.set_opt id) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair]
    at call
  cases hit : a.groups.val[id.val]? with
  | none => simp [hit] at call
  | some t =>
    rw [hit] at call
    cases Result.ok_injective call
    apply fixed <;> rfl

theorem remainder {m : Result Parser} (call : m = .ok q) (ok : Idle a s)
    (tail : Stays a s m) : Idle q.tree q.stack := tail _ call ok

theorem finish_clause (p : Parser) (part) :
    Stays p.tree p.stack (groups.Parser.finish_clause p part) := by
  intro q run prior
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,create,run⟩ := returned run
  obtain ⟨before,stack⟩ := output_body create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,back⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,_,run⟩ := returned run
  have mid : Idle u.tree u.stack := by rw [stack];exact prior.move before
  have saved := mid.move (group_update edit {clauses with branches,marker})
  apply remainder run saved
  repeat' extent_step

end Pass

end RustM4.ParserRoom.Extent
