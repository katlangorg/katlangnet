import Proofs.M4.SourceAnsweringPaths

/-! The sets of a cover. A set lists the bodies that it has seen, each call
only adds bodies, and a union that reports no change has added none. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».agreement

/-- The list and the index of a set hold the same bodies. -/
structure Good (x : agreement.Set) : Prop where
  keys : Aligned x.seen
  same : ∀ b : graph.Instance, Entry x.seen b 0#usize () ↔ b ∈ x.ids.val

variable {x y z : agreement.Set} {i : graph.Instance}

theorem Good.like (h : Good x) (ids : y.ids = x.ids) (seen : y.seen = x.seen) : Good y :=
  ⟨by rw [seen]; exact h.keys,by rw [seen,ids]; exact h.same⟩

/-- A new set is empty. -/
theorem good_empty (run : agreement.Set.empty = .ok x) : Good x ∧ x.ids.val = [] := by
  obtain ⟨t,make,keys,none,_⟩ := Ownership.empty Unit
  unfold agreement.Set.empty at run
  rw [make,bind_ok] at run
  cases Result.ok_injective run
  refine ⟨⟨keys,fun b => ⟨?_,fun hit => absurd hit List.not_mem_nil⟩⟩,rfl⟩
  rintro ⟨n,_,_,_,_,value⟩
  simp [none] at value

/-- A new body joins the list once. The bodies before it stay in front. -/
theorem Good.add (h : Good x) (run : agreement.Set.add x i = .ok y) :
    Good y ∧ (∀ b, b ∈ y.ids.val ↔ b ∈ x.ids.val ∨ b = i) ∧
      ∃ tail, y.ids.val = x.ids.val ++ tail := by
  unfold agreement.Set.add at run
  obtain ⟨⟨fresh,t⟩,insert,run⟩ := returned run
  obtain ⟨keys,new,all,old⟩ := Lookup.posted_unit h.keys insert
  cases fresh with
  | true =>
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    have mem : ∀ b, b ∈ v.val ↔ b ∈ x.ids.val ∨ b = i := by
      intro b
      rw [appended push,List.mem_append,List.mem_singleton]
    refine ⟨⟨keys,fun b => ?_⟩,mem,_,appended push⟩
    change Entry t b 0#usize () ↔ b ∈ v.val
    rw [all,h.same,mem]
    simp
  | false =>
    cases Result.ok_injective run
    have inside : i ∈ x.ids.val := by
      refine (h.same i).mp ?_
      by_contra no
      exact Bool.noConfusion (new.mpr no)
    refine ⟨⟨keys,fun b => ?_⟩,fun b => ⟨.inl,?_⟩,[],by simp⟩
    · change Entry t b 0#usize () ↔ b ∈ x.ids.val
      rw [old rfl]
      exact h.same b
    · rintro (hit | rfl)
      · exact hit
      · exact inside

private theorem joined : ∀ it (x : agreement.Set), ∀ xs, Rest it xs → Good x →
    Returns (fun y => Good y ∧ (∀ b, b ∈ y.ids.val ↔ b ∈ x.ids.val ∨ b ∈ xs) ∧
      ∃ tail, y.ids.val = x.ids.val ++ tail) (agreement.Set.include_loop it x) := by
  apply agreement.Set.include_loop.fixpoint_induct
    (motive := fun loop => ∀ it (x : agreement.Set), ∀ xs, Rest it xs → Good x →
      Returns (fun y => Good y ∧ (∀ b, b ∈ y.ids.val ↔ b ∈ x.ids.val ∨ b ∈ xs) ∧
        ∃ tail, y.ids.val = x.ids.val ++ tail) (loop it x))
  · frame_admissible
  intro loop ih it x xs rest h y run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨h,by simp,[],by simp⟩
  subst some_ eq
  obtain ⟨z,add,run⟩ := returned run
  obtain ⟨good,mem,tail,eq⟩ := h.add add
  obtain ⟨last,all,more,eq'⟩ := ih j z ys later good y run
  refine ⟨last,fun b => ?_,tail ++ more,by rw [eq',eq,List.append_assoc]⟩
  rw [all,mem,List.mem_cons,or_assoc]

private theorem runtime {b : Bool} {c : Option graph.Instance}
    (run : agreement.Set.runtime_from x c = .ok (b,y)) : y.ids = x.ids ∧ y.seen = x.seen := by
  unfold agreement.Set.runtime_from at run
  split at run
  · split at run
    · cases Result.ok_injective run
      exact ⟨rfl,rfl⟩
    · obtain ⟨_,_,run⟩ := returned run
      split at run <;> cases Result.ok_injective run <;> exact ⟨rfl,rfl⟩
  · cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

/-- A union holds both sets. Without a change the list is the old one. -/
theorem Good.include {b : Bool} (h : Good x) (run : agreement.Set.include x z = .ok (b,y)) :
    Good y ∧ (∀ c, c ∈ y.ids.val ↔ c ∈ x.ids.val ∨ c ∈ z.ids.val) ∧
      (b = false → y.ids = x.ids) := by
  unfold agreement.Set.include at run
  obtain ⟨⟨x1,flag⟩,first,run⟩ := returned run
  have same : x1.ids = x.ids ∧ x1.seen = x.seen := by
    split at first
    · obtain ⟨⟨b,x2⟩,from_,first⟩ := returned first
      have eq := runtime from_
      cases b with
      | true => cases Result.ok_injective first; exact eq
      | false =>
        obtain ⟨_,_,first⟩ := returned first
        cases Result.ok_injective first
        exact eq
    · obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      exact ⟨rfl,rfl⟩
  obtain ⟨it,start,run⟩ := returned run
  cases Result.ok_injective start
  obtain ⟨x3,loop,run⟩ := returned run
  have rest : Rest (core.slice.iter.Iter.mk (alloc.vec.Vec.deref z.ids) 0) z.ids.val := by
    simpa using rest_start (alloc.vec.Vec.deref z.ids)
  have good : Good {x1 with failure := x1.failure || z.failure} := h.like same.1 same.2
  obtain ⟨last,mem,tail,eq⟩ := joined _ _ _ rest good x3 loop
  change x3.ids.val = x1.ids.val ++ tail at eq
  have done : x3 = y ∧ (b = false → x1.ids.val.length = x3.ids.val.length) := by
    split at run
    · cases Result.ok_injective run
      exact ⟨rfl,nofun⟩
    · cases Result.ok_injective run
      refine ⟨rfl,fun no => ?_⟩
      have eq : alloc.vec.Vec.len x1.ids = alloc.vec.Vec.len y.ids := by
        rw [bne_eq_false_iff_eq] at no
        exact no
      simpa using congrArg UScalar.val eq
  obtain ⟨rfl,still⟩ := done
  refine ⟨last,fun c => ?_,fun no => ?_⟩
  · rw [mem,← same.1]
  · have size := still no
    rw [eq,List.length_append] at size
    have none : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [none,List.append_nil] at eq
    rw [← same.1]
    exact alloc.vec.Vec.ext _ _ eq

/-- The set of one direct namespace. -/
theorem good_base {n : Namespace} (run : agreement.base n = .ok y) :
    Good y ∧ ∀ c, c ∈ y.ids.val ↔ n = .Known c := by
  unfold agreement.base at run
  obtain ⟨x,make,run⟩ := returned run
  obtain ⟨good,none⟩ := good_empty make
  cases n with
  | Known b =>
    obtain ⟨last,mem,_⟩ := good.add run
    refine ⟨last,fun c => ?_⟩
    rw [mem,none]
    simp [eq_comm]
  | Pending | Value =>
    cases Result.ok_injective run
    exact ⟨good,fun c => by simp [none]⟩
  | Runtime | Failure =>
    cases Result.ok_injective run
    exact ⟨good.like rfl rfl,fun c => by simp [none]⟩

end RustM4.Configured.SourceAnswering
