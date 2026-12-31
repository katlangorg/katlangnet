import Proofs.M4.SourceDeclOrder

/-! Entering a source declaration can update the identity, member and
alias tables. Only the return from a More frame writes the postorder
log. A pending body has no such frame on the source path. The shared
marks change only on a second or later encounter. -/

namespace RustM4.SourceAdmission.Post

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk

variable {g : graph.Graph} {s z : Admit.Walk.Order} {i : graph.Instance}

private theorem members {ids : List graph.Member} {it} (tail : Rest it ids)
    (run : admission.order.Order.record_loop it s g i = .ok z) :
    (z.after,z.shared) = (s.after,s.shared) := by
  induction ids generalizing it s with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons m ids ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.order.Order.record_loop,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,t⟩,_,run⟩ := returned run
    cases b <;> cases h : s.duplicate <;>
      simp [core.option.Option.is_none,h] at run <;>
      have eq := ih rest run <;> exact eq

private theorem record (run : admission.order.Order.record s g i true = .ok z) :
    (z.after,z.shared) = (s.after,s.shared) := by
  rw [admission.order.Order.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨u,a⟩,first,run⟩ := returned run
  have keep : (u.after,u.shared) = (s.after,s.shared) := by
    simp only [↓reduceIte] at first
    obtain ⟨⟨_,_⟩,_,first⟩ := returned first
    obtain ⟨⟨_,_⟩,put,first⟩ := returned first
    cases Result.ok_injective first
    split at put
    · cases Result.ok_injective put
      rfl
    obtain ⟨⟨_,_⟩,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    cases Result.ok_injective put
    rfl
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  have preserved : (t.after,t.shared) = (u.after,u.shared) := by
    cases o with
    | none =>
      cases Result.ok_injective write
      rfl
    | some n =>
      obtain ⟨⟨_,_⟩,_,write⟩ := returned write
      cases Result.ok_injective write
      rfl
  simp only [core.slice.Slice.iter,bind_ok] at run
  have tail := rest_start (alloc.vec.Vec.deref a.properties)
  exact (members (s := t) (g := g) (i := i) (z := z) tail run).trans (preserved.trans keep)

theorem noParent {r : Network} (empty : g.levels.val = [])
    (each : ∀ p ∈ r.nodes, Children g true p (r.children p))
    (closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes) {i : graph.Instance} {a : graph.Algorithm}
    (mem : .Body i ∈ r.nodes) (read : g.bodies.val[i.val]? = some a) :
    a.parent = none := by
  cases eq : a.parent with
  | none => rfl
  | some k =>
    have link : bare (.Level k) ∈ r.children (.Body i) := by
      have arcs := each _ mem
      generalize r.children (.Body i) = es at arcs ⊢
      cases arcs with
      | body slot =>
        cases Option.some.inj (read.symm.trans slot)
        simp [bodyEdges,Structural.parents,eq]
    have next : .Level k ∈ r.nodes := closed _ mem _ link
    have read := each _ next
    generalize r.children (.Level k) = es at read
    cases read with
    | level hit => simp [empty] at hit

theorem noParent_of_bounds {a : graph.Algorithm} (parents : g.levels.val = [])
    (bounds : Remaining g) (read : g.bodies.val[i.val]? = some a) : a.parent = none := by
  cases eq : a.parent with
  | none => rfl
  | some k =>
    have small := (bounds.bodies _ (List.mem_of_getElem? read)).2.2.2.1 k (by simp [eq])
    simp [parents] at small

theorem enter_free {p : Part} {cs} {w v : Work} {jobs : List Task}
    (parents : g.levels.val = []) (free : ∀ i a, p = .Body i → g.bodies.val[i.val]? = some a → a.parent = none)
    (read : Children g true p cs)
    (stack : Stack w jobs) (width : jobs.length < Usize.max)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.after = s.after ∧ z.shared = s.shared ∧
    (if available g p then Stack v (.More p 0#usize::jobs) else Stack v jobs) := by
  obtain ⟨y,push,more⟩ := Stack.push stack (.More p 0#usize) width
  cases read with
  | @body i a ms body _ _ =>
    have get := (Admit.body_iff ..).mpr body
    cases pending : a.pending with
    | true =>
      have absent := free _ _ rfl body
      simp only [admission.order.enter,get,bind_ok,pending,absent,↓reduceIte,Bool.false_eq_true] at run
      cases Result.ok_injective run
      simpa [available,body,pending] using stack
    | false =>
      simp only [admission.order.enter,get,bind_ok,pending,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨t,step,run⟩ := returned run
      rw [push,bind_ok] at run
      cases Result.ok_injective run
      obtain ⟨left,right⟩ := Prod.mk.inj (record step)
      exact ⟨left,right,by simpa [available,body,pending] using more⟩
  | level level _ _ _ => simp [parents] at level
  | expr | rows | head | patterns =>
    simp only [admission.order.enter,push,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,more⟩

theorem entry_fields {p : Part} {cs} {w v : Work} {jobs : List Task}
    (parents : g.levels.val = []) (bounds : Remaining g) (read : Children g true p cs)
    (stack : Stack w jobs) (width : jobs.length < Usize.max)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.after = s.after ∧ z.shared = s.shared ∧
    (if available g p then Stack v (.More p 0#usize::jobs) else Stack v jobs) :=
  enter_free parents (fun _ _ _ hit => noParent_of_bounds parents bounds hit) read stack width run

theorem entry {p : Part} {cs} {w v : Work} {jobs : List Task}
    (parents : g.levels.val = []) (bounds : Remaining g) (read : Children g true p cs)
    (stack : Stack w jobs) (width : jobs.length < Usize.max)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.after = s.after ∧
    (if available g p then Stack v (.More p 0#usize::jobs) else Stack v jobs) := by
  obtain ⟨after,_,todo⟩ := entry_fields parents bounds read stack width run
  exact ⟨after,todo⟩

end RustM4.SourceAdmission.Post
