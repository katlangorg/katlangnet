import Proofs.M4.FlagSeeded

/-! Hoisted reads are charged to the output of the holder at the
member's own position. Visiting a projection or a helper does not
inspect its output again. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {c : Clause} {sites held : Nat}

theorem Seeded.cells {it : Iter graph.Node} {xs} (s : Seeded c sites held)
    (tail : Rest it xs) (word : graph.Name) (room : held + xs.length ≤ Usize.max) :
    ∃ t, Clause.hoisted_loop0_loop0 it c word = .ok t ∧
      Seeded t sites (held + xs.length) := by
  induction xs generalizing c held it with
  | nil =>
    rw [Clause.hoisted_loop0_loop0,exhausted tail,bind_ok]
    exact ⟨_,rfl,s⟩
  | cons n xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at room
    obtain ⟨_,_,set,next⟩ := s.store (by omega) n word
    obtain ⟨u,run,ok⟩ := ih next rest (by omega)
    rw [Clause.hoisted_loop0_loop0,get,bind_ok]
    exact ⟨u,by simp [set,run],ok.more (Nat.le_refl _) (by simp; omega)⟩

private theorem holders {it : Iter graph.Member} {ms costs} (s : Seeded c sites held)
    (tail : Rest it ms) (charges : List.Forall₂ (HolderCost g) ms costs)
    (room : held + costs.sum ≤ Usize.max) :
    ∃ t, Clause.hoisted_loop0 it c g = .ok t ∧ Seeded t sites (held + costs.sum) := by
  induction charges generalizing c held it with
  | nil =>
    rw [Clause.hoisted_loop0,exhausted tail,bind_ok]
    exact ⟨_,rfl,s⟩
  | @cons m fee tailMs fees one _ ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨p,a,prop,body,bill⟩ := one
    rw [List.sum_cons] at room ⊢
    rw [Clause.hoisted_loop0,get,bind_ok]
    have read := (Admit.property_iff ..).mpr prop
    have readBody := (Admit.body_iff ..).mpr body
    have skip : ∃ t, Clause.hoisted_loop0 j c g = .ok t ∧
        Seeded t sites (held + (fee + fees.sum)) := by
      obtain ⟨t,run,ok⟩ := ih s rest (by omega)
      exact ⟨t,run,ok.more (Nat.le_refl _) (by omega)⟩
    cases tag : a.assignment with
    | none => simpa only [read,readBody,tag,bind_ok,uncurry_apply_pair,Bool.false_eq_true,
        ↓reduceIte] using skip
    | some assignment =>
      cases assignment with
      | Projection | Helper =>
        simpa only [read,readBody,tag,bind_ok,uncurry_apply_pair,Bool.false_eq_true,
          ↓reduceIte] using skip
      | Holder =>
        simp only [beforeAssignment,tag] at bill
        obtain ⟨_,⟨xs,stored,rfl⟩,len⟩ := bill
        have items : graph.Graph.bundle_items g a.output = .ok (alloc.vec.Vec.deref xs) := by
          simp [graph.Graph.bundle_items,fetch,stored]
        obtain ⟨t,run,next⟩ := s.cells (rest_start (alloc.vec.Vec.deref xs)) p.name
          (by rw [deref_val,len]; omega)
        rw [deref_val,len] at next
        obtain ⟨u,finish,ok⟩ := ih next rest (by omega)
        refine ⟨u,?_,ok.more (Nat.le_refl _) (by omega)⟩
        simp only [read,readBody,tag,bind_ok,uncurry_apply_pair,↓reduceIte,items,
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run,finish]

def splices (g : graph.Graph) (a : graph.Algorithm) :=
  total (fromHolder g) a.properties.val

theorem Seeded.hoisted (s : Seeded c sites held) {id : graph.Instance} {a}
    (edges : Edges g) (read : g.bodies.val[id.val]? = some a)
    (room : held + splices g a ≤ Usize.max) :
    ∃ t, Clause.hoisted c g id = .ok t ∧ Seeded t sites (held + splices g a) := by
  have body := (Admit.body_iff ..).mpr read
  simp only [Clause.hoisted,body,core.slice.Slice.iter,bind_ok]
  exact holders (costs := a.properties.val.map (fromHolder g)) s (rest_start _) (by
    rw [deref_val]
    exact holder_sizes edges (List.mem_of_getElem? read)) room

end RustM4.FixedMiss
