import Proofs.M4.CaptureIndex
import Proofs.M4.Classes

/-! The comparison tables that a submission leaves for its pending
clauses. Visiting a part stores at most one class under its own
address, or two for a family. An entry that is already there takes no
space, so a full table is no obstacle to it. A new entry was pushed by
the call itself, so there was room. The search for a conflict only
reads the two tables, whatever it finds. What the classes describe is
a separate claim. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

namespace SourceJoinCatalog

variable {g : graph.Graph} {acc : Slice host.Access} {s u : admission.written.Shapes}
  {t v : admission.declarations.Tracker} {n : Nat}

/-- Equal parts share a class and a repeated part keeps its address.
The two lengths can differ, so each one has its own bound. -/
private structure Within (s : admission.written.Shapes) (n : Nat) : Prop where
  valid : Written.Catalogued s
  classes : s.classes.keys.val.length ≤ n
  addresses : s.table.entries.val.length ≤ n

private theorem Within.more {m} (ok : Within s n) (le : n ≤ m) : Within s m :=
  ⟨ok.valid,ok.classes.trans le,ok.addresses.trans le⟩

/-- A new tracker has room for a full table, so it holds nothing. -/
private theorem initial (make : admission.declarations.Tracker.new = .ok t) :
    Within t.exact 0 := by
  obtain ⟨_,blank,valid,⟨classes,addresses⟩,_⟩ := Written.fresh
  unfold admission.declarations.Tracker.new at make
  rw [blank,bind_ok] at make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  exact ⟨valid,by dsimp only; omega,by dsimp only; omega⟩

private theorem interned {c d : catalog.Catalog} {k : catalog.Key} {r}
    (ok : RustM3.Names.Indexed c) (call : catalog.Catalog.intern c k = .ok (r,d)) :
    RustM3.Names.Indexed d ∧ d.keys.val.length ≤ c.keys.val.length + 1 := by
  obtain ⟨answer,read,_⟩ := RustM3.Names.find ok k
  have step := call
  unfold catalog.Catalog.intern at step
  rw [read,bind_ok] at step
  cases answer with
  | some =>
    cases Result.ok_injective step
    exact ⟨ok,Nat.le_succ _⟩
  | none =>
    obtain ⟨keys,push,_⟩ := returned step
    have room := keys.property
    rw [Access.Root.appended push,List.length_append,List.length_singleton] at room
    obtain ⟨_,_,_,run,valid,_,grown⟩ := RustM3.Names.intern ok k room
    cases Result.ok_injective (run.symm.trans call)
    refine ⟨valid,?_⟩
    split at grown
    · simp [grown.2.2]
    simp [grown]

private theorem inserted {a b : scope.Index Usize} {i j x fresh} (ok : Ownership.Aligned a)
    (call : scope.Index.insert a i j x = .ok (fresh,b)) :
    Ownership.Aligned b ∧ b.entries.val.length ≤ a.entries.val.length + 1 := by
  have valid := ok.inserted call
  unfold scope.Index.insert at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨⟨_,added⟩,keys⟩,step,call⟩ := returned call
  have same : b.keys = keys := by
    cases added with
    | true =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      rfl
    | false =>
      cases Result.ok_injective call
      rfl
  refine ⟨valid,?_⟩
  rw [←valid.size,←ok.size,same]
  exact (interned ok.keys step).2

private theorem stored {i j k} (ok : Within s n)
    (call : admission.written.Shapes.put s i j k = .ok u) : Within u (n + 1) := by
  unfold admission.written.Shapes.put at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_⟩,second,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨listed,classes⟩ := interned ok.valid.listed first
  obtain ⟨aligned,addresses⟩ := inserted ok.valid.addresses second
  exact ⟨⟨listed,aligned⟩,classes.trans (Nat.add_le_add_right ok.classes 1),
    addresses.trans (Nat.add_le_add_right ok.addresses 1)⟩

private theorem visited {p} (ok : Within s n)
    (call : admission.written.Shapes.visit s g acc p = .ok u) : Within u (n + 2) := by
  unfold admission.written.Shapes.visit at call
  cases p with
  | Body =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,members,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨family,_,call⟩ := returned call
    cases family with
    | true =>
      obtain ⟨_,_,call⟩ := returned call
      exact stored (stored ok members) call
    | false =>
      cases Result.ok_injective call
      exact (stored ok members).more (Nat.le_succ _)
  | Level | Head =>
    cases Result.ok_injective call
    exact ok.more (Nat.le_add_right _ _)
  | Expr =>
    obtain ⟨_,_,call⟩ := returned call
    exact (stored ok call).more (Nat.le_succ _)
  | Rows | Patterns =>
    iterate 4 obtain ⟨_,_,call⟩ := returned call
    exact (stored ok call).more (Nat.le_succ _)

private theorem filled {it : Iter preflight.Part} {ps : List preflight.Part}
    (tail : Rest it ps) (ok : Within t.exact n)
    (call : admission.declarations.Tracker.add_loop0 it t g acc = .ok v) :
    Within v.exact (n + 2 * ps.length) := by
  induction ps generalizing it t n with
  | nil =>
    rw [admission.declarations.Tracker.add_loop0,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons p ps ih =>
    obtain ⟨_,step,rest⟩ := RustM2.more tail
    rw [admission.declarations.Tracker.add_loop0,step,bind_ok] at call
    obtain ⟨_,visit,call⟩ := returned call
    refine (ih rest (visited ok visit) call).more ?_
    rw [List.length_cons]
    omega

private theorem searched {it : Iter graph.Instance} {ids : List graph.Instance} {held ans}
    (tail : Rest it ids)
    (call : admission.declarations.Tracker.add_loop1 it t g held = .ok (ans,v)) :
    v.exact = t.exact := by
  induction ids generalizing it t held with
  | nil =>
    rw [admission.declarations.Tracker.add_loop1,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    rfl
  | cons i ids ih =>
    obtain ⟨_,step,rest⟩ := RustM2.more tail
    rw [admission.declarations.Tracker.add_loop1,step,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨first,_,call⟩ := returned call
    cases first with
    | none =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      have same := ih rest call
      exact same
    | some =>
      obtain ⟨field,_,call⟩ := returned call
      cases field with
      | none => exact ih rest call
      | some =>
        obtain ⟨_,_,call⟩ := returned call
        exact ih rest call

end SourceJoinCatalog

open SourceJoinCatalog in
theorem source_join_catalog {g : graph.Graph} {acc : Slice host.Access}
    {order : admission.order.Order} {start out : admission.declarations.Tracker}
    {ans : Option admission.Conflict}
    (make : admission.declarations.Tracker.new = .ok start)
    (call : admission.declarations.Tracker.add start g acc order = .ok (ans,out)) :
    Written.Catalogued out.exact ∧
    out.exact.classes.keys.val.length ≤ 2 * order.after.val.length ∧
    out.exact.table.entries.val.length ≤ 2 * order.after.val.length := by
  unfold admission.declarations.Tracker.add at call
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨_,visits,search⟩ := returned call
  have ok := filled (rest_start _) (initial make) visits
  rw [←searched (rest_start _) search,Nat.zero_add,deref_val] at ok
  exact ⟨ok.valid,ok.classes,ok.addresses⟩

end RustM4.Clauses
