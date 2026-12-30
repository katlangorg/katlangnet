import Proofs.M4.ScopeQueue

/-! A binder index is keyed by a whole signature. Entering a body
uses its own head or the arm's head, never a nested child merely
because the child itself occupies a list slot. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {i : graph.Instance} {n : graph.Node}
  {r : scope.Occurrence} {ts jobs : Jobs}

def DeclaredHead (g : graph.Graph) (id : graph.Patterns) : Prop :=
  ∃ a ∈ g.bodies.val, a.parameters = id ∨ ∃ b ∈ a.arms.val, b.patterns = id

def HeadKeys (g : graph.Graph) (xs : Jobs) : Prop :=
  ∀ e : scope.Entry, .Enter e ∈ xs → DeclaredHead g e.signature

private theorem property_key {id m}
    (call : propertyTask g id m = some (.Enter e)) : DeclaredHead g e.signature := by
  unfold propertyTask at call
  obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_,body,call⟩ := Option.bind_eq_some_iff.mp call
  split at call
  · contradiction
  cases Option.some.inj call
  exact ⟨_,List.mem_of_getElem? body,.inl rfl⟩

theorem adopted.keys {rows} (tasks : adopted g e rows a jobs)
    (read : g.bodies.val[e.body.val]? = some a) : HeadKeys g jobs := by
  intro x hit
  unfold adopted at tasks
  split at tasks
  · obtain ⟨index,get⟩ := List.mem_iff_getElem?.mp hit
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [tasks.1] at low
    have high := lt_of_lt_of_le low a.arms.property
    let j := Usize.ofNatCore index (by simp [Usize.max,Usize.numBits] at high ⊢; omega)
    have arm := tasks.2 j _ (List.getElem?_eq_getElem low)
    cases Option.some.inj (arm.symm.trans get)
    exact ⟨_,List.mem_of_getElem? read,.inr ⟨_,List.getElem_mem low,rfl⟩⟩
  obtain ⟨_,_,rfl⟩ := tasks
  simp only [orderTasks,List.mem_append] at hit
  rcases hit with (opened|member)|out
  · obtain ⟨_,_,bad⟩ := List.mem_map.mp opened
    cases bad
  · obtain ⟨_,_,call⟩ := List.mem_filterMap.mp member
    exact property_key call
  obtain ⟨_,_,bad⟩ := List.mem_map.mp out
  cases bad

private theorem block_key {term next} (follow : continues g p n r term = some next)
    (eq : scope.Task.Enter e = next) : DeclaredHead g e.signature := by
  subst next
  unfold continues at follow
  split at follow
  · obtain ⟨_,body,hit⟩ := Option.map_eq_some_iff.mp follow
    unfold below at hit
    split at hit <;> cases hit <;> exact ⟨_,List.mem_of_getElem? body,.inl rfl⟩
  cases Option.some.inj follow

theorem HeadKeys.after {x ys} (keys : HeadKeys g (x :: ts)) (step : Event g p s ts x t ys) :
    HeadKeys g ys := by
  have rest : HeadKeys g ts := fun _ h => keys _ (List.mem_cons_of_mem _ h)
  cases step with
  | shared | present | last => exact rest
  | openLevel slot _ registered =>
    obtain ⟨_,_,_,_,_,_,_,picked⟩ := registered.placed
    intro task mem
    exact (List.mem_append.mp mem).elim (picked.keys slot.body task) (rest task)
  | occurrence _ _ _ follow _ =>
    intro task mem
    exact (List.mem_cons.mp mem).elim (block_key follow) (rest task)
  | child =>
    intro task mem
    simp only [List.mem_cons,reduceCtorEq,false_or] at mem
    exact rest _ mem

theorem Prefix.keys {xs ys} (path : Prefix g p s xs t ys) (start : HeadKeys g xs) :
    HeadKeys g ys := by
  induction path with
  | refl => exact start
  | next _ step ih => exact ih.after step

end RustM4.Ownership
