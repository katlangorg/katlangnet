import Proofs.M4.Iteration
import Proofs.M4.RootReturns
import Proofs.Unicode
import Proofs.Write

/-! Closing a scope publishes its waiting families in the order of its
own table. Completing a family may report problems and may reclassify
that family, but every group keeps its branches. The enclosing body then
gains one reference to the completed family. A property of the tree and
of the families still waiting that survives this step holds at the end,
when none is left. Only the successful return of the call is assumed. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser parser.declarations

namespace SourceFamilyDrain

open RustM2 RustM3 Access.Root

variable {p q : Parser} {a : raw.Tree} {d : Declarations} {k : raw.Group}

private abbrev Reclassified (a b : raw.Tree) : Prop :=
  b = {a with groups := b.groups} ∧
  ∀ j : Nat, b.groups.val[j]?.map (·.branches) = a.groups.val[j]?.map (·.branches)

private theorem edited {g : raw.Clauses} {back kind}
    (call : groups.Tree.clauses_mut a k = .ok (g,back)) :
    Reclassified a (back {g with grouping := kind}) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice k = .ok (a.groups.val[k.val]?,a.groups.slice.set_opt k) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.groups.val[k.val]? with
  | none => simp [hit] at call
  | some x =>
    rw [hit] at call
    cases Result.ok_injective call
    refine ⟨rfl,fun j => ?_⟩
    change (write a.groups k {g with grouping := kind}).val[j]?.map _ = _
    rw [write_val]
    by_cases same : k.val = j
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose,hit]
      rfl
    rw [List.getElem?_set_ne same]

private theorem arities {id ref output}
    (call : groups.Parser.check_arities p id ref output = .ok q) :
    ∃ r, q = {p with input := r} := by
  rw [groups.Parser.check_arities] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨r,_,call⟩ := returned call
  exact ⟨r,(Result.ok_injective call).symm⟩

private theorem complete_group (call : groups.Parser.complete_group p k = .ok q) :
    Reclassified p.tree q.tree ∧ q.declarations = p.declarations ∧
    q.stack = p.stack ∧ q.result = p.result := by
  rw [groups.Parser.complete_group] at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨edited edit,rfl,rfl,rfl⟩
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call
      exact ⟨⟨rfl,fun _ => rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨_,parameters,call⟩ := returned call
    obtain ⟨_,rfl⟩ := arities parameters
    obtain ⟨_,rfl⟩ := arities call
    exact ⟨⟨rfl,fun _ => rfl⟩,rfl,rfl,rfl⟩

private theorem found {i : Usize} {t : Table} (read : Declarations.table d i = .ok t) :
    d.tables.val[i.val]? = some t := by
  simp only [Declarations.table,fetch,deref_val,bind_ok] at read
  cases hit : d.tables.val[i.val]? with
  | none => simp [hit] at read
  | some x =>
    rw [hit] at read
    exact congrArg some (Result.ok_injective read)

private theorem head {s : ScopeState} {i : Usize} {t : Table}
    (hit : d.tables.val[s.table.val]? = some t)
    (read : groups.Declarations.ordered d s i = .ok k) :
    t.order.val.drop i.val =
      k :: t.order.val.drop (core.num.Usize.saturating_add i 1#usize).val := by
  rw [groups.Declarations.ordered] at read
  obtain ⟨x,lookup,read⟩ := returned read
  cases Option.some.inj (hit.symm.trans (found lookup))
  simp only [fetch,deref_val,bind_ok] at read
  cases here : t.order.val[i.val]? with
  | none => simp [here] at read
  | some j =>
    rw [here] at read
    cases Result.ok_injective read
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
    have more : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
      have room := lt.trans_le t.order.property
      simpa using add_val i 1#usize (by simp;omega)
    rw [more,List.drop_eq_getElem_cons lt,eq]

private abbrev Parts := reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
  Declarations × Stack × Option raw.Node

private abbrev Drains (P : raw.Tree → List raw.Group → Prop) (a : raw.Tree) (d : Declarations)
    (s : Stack) (o : Option raw.Node) (table n i : Usize) (m : Result Parts) :=
  Returns (fun out => ∀ t : Table, d.tables.val[table.val]? = some t →
    t.order.val.length = n.val → P a (t.order.val.drop i.val) →
    out.2.2.2.1 = d ∧ out.2.2.2.2.1 = s ∧ out.2.2.2.2.2 = o ∧ P out.2.1 []) m

private theorem drain {body : raw.Body} {P : raw.Tree → List raw.Group → Prop}
    (step : ∀ a b t k ks, P a (k :: ks) → Reclassified a b →
      raw.Tree.declare b body (.Clauses k) = .ok t → P t ks)
    (table place items opens n) : ∀ r a v d s o i, Drains P a d s o table n i
      (groups.Parser.complete_groups_loop r a v d s o body table place items opens n i) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct body table place items opens n
    (motive := fun loop => ∀ r a v d s o i, Drains P a d s o table n i (loop r a v d s o i))
  · frame_admissible
  intro loop ih r a v d s o i out call t hit size prior
  dsimp only at call
  split at call
  case isFalse done =>
    cases Result.ok_injective call
    have all : t.order.val.length ≤ i.val := by
      rw [size]
      exact Nat.le_of_not_gt (by simpa [UScalar.lt_equiv] using done)
    rw [List.drop_eq_nil_of_le all] at prior
    exact ⟨rfl,rfl,rfl,prior⟩
  obtain ⟨k,read,call⟩ := returned call
  obtain ⟨u,finish,call⟩ := returned call
  obtain ⟨w,put,call⟩ := returned call
  obtain ⟨_,add,call⟩ := returned call
  cases Result.ok_injective add
  obtain ⟨kept,tables,stack,result⟩ := complete_group finish
  rw [head hit read] at prior
  obtain ⟨tables',stack',result',last⟩ := ih u.input w u.numbers u.declarations u.stack u.result
    _ out call t (by rw [tables];exact hit) size (step _ _ _ _ _ prior kept put)
  exact ⟨tables'.trans tables,stack'.trans stack,result'.trans result,last⟩

end SourceFamilyDrain

theorem source_family_drain {p q : Parser} {s : ScopeState}
    (call : groups.Parser.complete_groups p s = .ok q)
    (P : raw.Tree → List raw.Group → Prop)
    (init : P p.tree ((p.declarations.tables.val[s.table.val]?.map (·.order.val)).getD []))
    (step : ∀ (a b t : raw.Tree) k ks, P a (k :: ks) →
      b = {a with groups := b.groups} →
      (∀ j : Nat, b.groups.val[j]?.map (·.branches) = a.groups.val[j]?.map (·.branches)) →
      raw.Tree.declare b s.body (.Clauses k) = .ok t → P t ks) :
    q.declarations = p.declarations ∧ q.stack = p.stack ∧ q.result = p.result ∧ P q.tree [] := by
  rw [groups.Parser.complete_groups] at call
  obtain ⟨t,lookup,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_,_⟩,loop,call⟩ := returned call
  cases Result.ok_injective call
  have hit := SourceFamilyDrain.found lookup
  rw [hit] at init
  exact SourceFamilyDrain.drain (P := P)
    (fun _ _ _ _ _ prior kept => step _ _ _ _ _ prior kept.1 kept.2)
    _ _ _ _ _ _ _ _ _ _ _ _ _ loop t hit rfl init

end RustM4.SourceAdmission
