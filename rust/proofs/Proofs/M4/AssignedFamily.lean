import Proofs.M4.AssignedNode
import Proofs.M4.AssignedMembers

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem familyLoop {xs : List graph.Arm} {it} (tail : Rest it xs)
    (ok : Catalogued s) (ready : Scheduled g s (arms xs))
    (refer : ∀ i, bare (.Body i) ∈ arms xs → ∃ b, g.bodies.val[i.val]? = some b)
    (space : k.symbols.val.length + 5 * xs.length ≤ Usize.max) :
    ∃ r, admission.written.Shapes.family_loop it s g k = .ok r ∧
      r.coefficients = k.coefficients ∧
      ∀ l, Marked s l → r.symbols.val = k.symbols.val ++ xs.flatMap (arm g l) := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.family_loop,exhausted tail,bind_ok]
    exact ⟨k,rfl,rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have present : Known s 2#usize a.patterns :=
      ready (bare (.Head a.patterns)) (by simp [arms])
    obtain ⟨id,entry⟩ := present
    have read := parameters ok.addresses entry
    obtain ⟨b,refers⟩ := refer a.body (by simp [arms])
    simp only [List.length_cons] at space
    obtain ⟨out,add,size⟩ := RustM2.push k.symbols id (by omega)
    obtain ⟨t,pack,code,nums⟩ := block (k := {k with symbols := out}) refers (by simp [size];omega)
    have width := blockWidth b
    have later : ∀ e ∈ arms xs, e ∈ arms (a::xs) := by
      intro e he
      simp only [arms,List.flatMap_cons]
      exact List.mem_append_right _ he
    obtain ⟨r,run,same,words⟩ := ih (k := t) rest
      (fun e he => ready e (later e he)) (fun i hi => refer i (later _ hi))
      (by simp [code,size];omega)
    refine ⟨r,?_,same.trans nums,?_⟩
    · rw [admission.written.Shapes.family_loop,get,bind_ok]
      simp [read,add,pack,run]
    intro l valid
    simp [words l valid,code,size,valid _ _ _ entry,arm,parentage,refers]

theorem familyKey {i : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a)
    (ok : Catalogued s) (ready : Scheduled g s (arms a.arms.val))
    (refer : ∀ j, bare (.Body j) ∈ arms a.arms.val → ∃ b, g.bodies.val[j.val]? = some b)
    (room : Room g acc) :
    ∃ k, admission.written.Shapes.family s g i = .ok k ∧ Described g acc s 4#usize i k := by
  have enough := room.branches _ (List.mem_of_getElem? read)
  have tail : Rest ⟨alloc.vec.Vec.deref a.arms,0⟩ a.arms.val := by
    simpa only [deref_val] using rest_start (alloc.vec.Vec.deref a.arms)
  obtain ⟨k,build,nums,words⟩ := familyLoop (k := blank) tail ok ready refer
    (by simpa [blank] using enough)
  refine ⟨k,?_,?_⟩
  · simp [admission.written.Shapes.family,newKey,(Admit.body_iff g i a).mpr read,
      core.slice.Slice.iter,build]
  intro l marked
  simp [description,fields,read,words l marked,nums,blank]

end RustM4.Written.Keys
