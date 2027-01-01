import Proofs.M4.SourceLocatingLow

/-! The settlement writes two tables of the scopes: the excluded names and the
inputs of each level. Every level stays, and an input has a stored name. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve

/-- Scopes with one level for each body and only stored names for the inputs. -/
structure Seated (g : graph.Graph) (s : scope.Scopes) : Prop where
  levels : s.levels.val.length = g.bodies.val.length
  names : ∀ b ∈ s.inferred.entries.val, b.capture.name.val < g.names.words.val.length

variable {g : graph.Graph} {s u : scope.Scopes} {f t : «structure».Facts}

/-- A write of no value changes no list. -/
theorem unset {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    unfold _root_.List.set_opt
    split
    · rfl
    · rw [ih]

private theorem replace_mem {α : Type} {x y : scope.Index α} {i j : Usize} {v : α}
    (run : scope.Index.replace x i j v = .ok y) : ∀ e ∈ y.entries.val,
      e ∈ x.entries.val ∨ e = v := by
  rw [scope.Index.replace] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨id,fresh⟩,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  intro e hit
  split at run
  · obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    change e ∈ _ at hit
    rw [Access.Root.appended push] at hit
    rcases List.mem_append.mp hit with hit | hit
    · exact .inl hit
    · exact .inr (List.mem_singleton.mp hit)
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      x.entries.slice id = .ok (x.entries.val[id.val]?,x.entries.slice.set_opt id) :=
    RustM3.update _ _
  cases read : x.entries.val[id.val]? with
  | none =>
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    change e ∈ (x.entries.slice.set_opt id none).val at hit
    rw [Slice.set_opt_val_eq] at hit
    rw [unset] at hit
    exact .inl hit
  | some _ =>
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    change e ∈ (RustM3.write x.entries id v).val at hit
    rw [RustM3.write_val] at hit
    exact List.mem_or_eq_of_mem_set hit

/-- A step of an iterator returns one of its items. -/
private theorem next_mem {α : Type} {it j : core.slice.iter.Iter α} {x : α}
    (run : core.slice.iter.IteratorSliceIter.next it = .ok (some x,j)) :
    x ∈ it.slice.val ∧ j.slice = it.slice := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run <;> cases Result.ok_injective run
  exact ⟨List.getElem_mem _,rfl⟩

/-- Excluding a name keeps the levels and their inputs. -/
theorem Seated.exclude {i : graph.Instance} {n b} (h : Seated g s)
    (run : scope.Scopes.exclude s i n = .ok (b,u)) : Seated g u := by
  rw [scope.Scopes.exclude] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨h.levels,h.names⟩

private theorem promotions (g : graph.Graph) (i : graph.Instance) :
    ∀ it s, (∀ p ∈ it.slice.val, p.name.val < g.names.words.val.length) → Seated g s →
      Returns (Seated g) (inputs.Facts.publish_inputs_loop it g s i) := by
  apply inputs.Facts.publish_inputs_loop.fixpoint_induct g i
    (motive := fun loop => ∀ it s,
      (∀ p ∈ it.slice.val, p.name.val < g.names.words.val.length) → Seated g s →
      Returns (Seated g) (loop it s))
  · frame_admissible
  intro loop ih it s all h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some x =>
    obtain ⟨here,same⟩ := next_mem step
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,write,run⟩ := returned run
    refine ih j _ (by rw [same]; exact all) ?_ _ run
    rw [scope.Scopes.promote] at write
    obtain ⟨_,place,write⟩ := returned write
    cases Result.ok_injective write
    refine ⟨h.levels,fun b hit => ?_⟩
    rcases replace_mem place b hit with hit | rfl
    · exact h.names b hit
    · exact all x here

/-- The published inputs of a level have stored names. -/
theorem Seated.publish {i : graph.Instance} (h : Seated g s) (low : Lodged g f)
    (run : inputs.Facts.publish_inputs f g s i = .ok u) : Seated g u := by
  rw [inputs.Facts.publish_inputs] at run
  obtain ⟨x,read,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  refine promotions g i _ s ?_ h u run
  rw [deref_val]
  exact (low.kept x (SourceScheduledRewriting.summary_mem read)).2

end RustM4.Configured.SourceLocating
