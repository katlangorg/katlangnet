import Proofs.M4.Iteration
import Relations.M4.Architecture

/-! The three flat fields in a registered level's coherence key. Each
input item contributes at most one symbol, including a non-binding
pattern, which contributes nothing. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2 Structural
open katlang_kernel.admission.provenance

abbrev Symbols := Vec Usize

theorem parameter_names {xs : List graph.Pattern} {it : Iter graph.Pattern} {v : Symbols}
    (rest : Rest it xs) (cap : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, description_loop0 it v = .ok w ∧ w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing it v with
  | nil => exact ⟨v,by rw [description_loop0,exhausted rest,bind_ok];rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more rest
    simp only [List.length_cons] at cap ⊢
    rw [description_loop0,step,bind_ok]
    have skip : ∃ w, description_loop0 j v = .ok w ∧ w.val.length ≤ v.val.length + (xs.length + 1) := by
      obtain ⟨w,run,len⟩ := ih next (v := v) (by omega)
      exact ⟨w,run,by omega⟩
    cases kind : x.kind with
    | Bind b =>
      obtain ⟨u,put,eq⟩ := RustM2.push v b.name (by omega)
      have len : u.val.length = v.val.length + 1 := by simp [eq]
      obtain ⟨w,run,size⟩ := ih next (v := u) (by omega)
      exact ⟨w,by simp [kind,put,run],by omega⟩
    | _ => simpa [kind] using skip

theorem member_ids {xs : List graph.Member} {it : Iter graph.Member} {v : Symbols}
    (rest : Rest it xs) (cap : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, description_loop1 it v = .ok w ∧ w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing it v with
  | nil => exact ⟨v,by rw [description_loop1,exhausted rest,bind_ok];rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more rest
    simp only [List.length_cons] at cap ⊢
    rw [description_loop1,step,bind_ok]
    obtain ⟨u,put,eq⟩ := RustM2.push v x (by omega)
    have len : u.val.length = v.val.length + 1 := by simp [eq]
    obtain ⟨w,run,size⟩ := ih next (v := u) (by omega)
    exact ⟨w,by simp [put,run],by omega⟩

theorem open_ids {xs : List graph.Node} {it : Iter graph.Node} {v : Symbols}
    (rest : Rest it xs) (cap : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, description_loop2 it v = .ok w ∧ w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing it v with
  | nil => exact ⟨v,by rw [description_loop2,exhausted rest,bind_ok];rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more rest
    simp only [List.length_cons] at cap ⊢
    rw [description_loop2,step,bind_ok]
    obtain ⟨u,put,eq⟩ := RustM2.push v x (by omega)
    have len : u.val.length = v.val.length + 1 := by simp [eq]
    obtain ⟨w,run,size⟩ := ih next (v := u) (by omega)
    exact ⟨w,by simp [put,run],by omega⟩

end RustM4.Host
