import Proofs.M4.SourceCopyInner

/-! Initial roots and nested bodies use different entry conditions.
In both iterators a fresh body goes above all earlier work. Repeating
a handle cannot schedule its body twice, even across a module. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

variable {g h t : graph.Graph} {c d u : Copies} {xs : List materialization.copy.Task}
  {js ks : List graph.Instance}

theorem Enqueued.trans (one : Enqueued g c h d xs js)
    (two : Enqueued h d t u (js.reverse.map materialization.copy.Task.Body ++ xs) ks) :
    Enqueued g c t u xs (js ++ ks) := by
  refine ⟨two.ok,?_,?_,one.prefixBefore.trans two.prefixBefore,?_,?_,
    fun i j hit => two.old _ _ (one.old i j hit),?_⟩
  · rw [two.frame,one.frame]
  · rw [two.table,one.table]
  · rw [two.size,one.size,List.length_append,Nat.add_assoc]
  · simpa only [List.reverse_append,List.map_append,List.append_assoc] using two.pending
  intro i mem
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨absent,j,get⟩ := one.fresh _ left
    exact ⟨absent,j,two.old _ _ get⟩
  obtain ⟨absent,found⟩ := two.fresh _ right
  exact ⟨fun ⟨j,get⟩ => absent ⟨j,one.old _ _ get⟩,found⟩

private theorem next_body (nested : Bool) {i : graph.Instance} {a : graph.Algorithm}
    (ok : CopyState g c) (work : Stack c.work xs) (get : g.bodies.val[i.val]? = some a)
    (room : g.bodies.val.length < Usize.max) (tasks : xs.length < Usize.max) :
    ∃ d h js, (if nested then Copies.inner c g i else Copies.reach c g i) = .ok (d,h) ∧
      Enqueued g c h d xs js ∧ js.Sublist [i] ∧
      (nested = false ∨ a.module = none → ∃ j, Ownership.Entry d.bodies i 0#usize j) := by
  cases nested
  · obtain ⟨d,h,js,call,step,sub,hit⟩ := reach_body ok work get room tasks
    exact ⟨d,h,js,call,step,sub,fun _ => hit⟩
  obtain ⟨d,h,js,call,step,sub,hit⟩ := inner_body ok work get room tasks
  exact ⟨d,h,js,call,step,sub,fun cond => hit (cond.resolve_left (by decide))⟩

private theorem older (one : Enqueued g c h d xs js) {i : graph.Instance} {a : graph.Algorithm}
    (get : g.bodies.val[i.val]? = some a) : h.bodies.val[i.val]? = some a := by
  obtain ⟨_,eq⟩ := one.prefixBefore
  rwa [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]

theorem enqueue_bodies (nested : Bool) {it : Iter graph.Instance} {is₀ : List graph.Instance}
    (tail : Rest it is₀) (ok : CopyState g c) (work : Stack c.work xs)
    (read : ∀ i ∈ is₀, ∃ a, g.bodies.val[i.val]? = some a)
    (room : g.bodies.val.length + is₀.length ≤ Usize.max)
    (tasks : xs.length + is₀.length ≤ Usize.max) :
    ∃ d h js, (if nested then Copies.enter_loop it c g = .ok (d,h)
        else Copies.of_loop0 it g c = .ok (h,d)) ∧
      Enqueued g c h d xs js ∧ js.Sublist is₀ ∧ js.Nodup ∧
      ∀ i ∈ is₀, ∀ a, g.bodies.val[i.val]? = some a → nested = false ∨ a.module = none →
        ∃ j, Ownership.Entry d.bodies i 0#usize j := by
  induction is₀ generalizing it g c xs with
  | nil =>
    refine ⟨c,g,[],?_,.same ok work,.refl _,.nil,by simp⟩
    cases nested
    · rw [ite_eq_right (by decide),Copies.of_loop0,exhausted tail,bind_ok]; rfl
    rw [ite_eq_left rfl,Copies.enter_loop,exhausted tail,bind_ok]; rfl
  | cons i is₀ ih =>
    obtain ⟨it',get,rest⟩ := more tail
    obtain ⟨a,first⟩ := read i List.mem_cons_self
    rw [List.length_cons] at room tasks
    obtain ⟨d,h,js,call,step,sub,hit⟩ :=
      next_body nested ok work first (by omega) (by omega)
    have size : js.length ≤ 1 := sub.length_le
    obtain ⟨u,t,ks,loop,final,kept,once,done⟩ := ih rest step.ok step.pending
      (fun j m => (read j (List.mem_cons_of_mem _ m)).imp fun _ => older step)
      (by rw [step.size]; omega)
      (by simp only [List.length_append,List.length_map,List.length_reverse];omega)
    refine ⟨u,t,js ++ ks,?_,step.trans final,sub.append kept,?_,?_⟩
    · cases nested
      · simp only [Bool.false_eq_true,↓reduceIte] at call loop ⊢
        rw [Copies.of_loop0,get,bind_ok]
        change Aeneas.Std.bind (Copies.reach c g i) _ = _
        rw [call,bind_ok]
        exact loop
      simp only [↓reduceIte] at call loop ⊢
      rw [Copies.enter_loop,get,bind_ok]
      change Aeneas.Std.bind (Copies.inner c g i) _ = _
      rw [call,bind_ok]
      exact loop
    · refine List.nodup_append.mpr ⟨(List.nodup_singleton i).sublist sub,once,?_⟩
      rintro j m _ h rfl
      exact (final.fresh _ h).1 (step.fresh _ m).2
    intro j mem b stored cond
    rcases List.mem_cons.mp mem with rfl | m
    · cases Option.some.inj (first.symm.trans stored)
      obtain ⟨k,old⟩ := hit cond
      exact ⟨k,final.old _ _ old⟩
    exact done j m b (older step stored) cond

end RustM4.Clauses
