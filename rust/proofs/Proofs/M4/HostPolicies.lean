import Proofs.M4.HostFold

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

theorem names (n : graph.Names) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.declarations_loop2_loop0 it n b = .ok (n,c) ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, x.val < n.words.val.length) := by
  refine each (fun x : graph.Name => x.val < n.words.val.length) (fun c => (n,c))
    (fun j => host.bounds.declarations_loop2_loop0 j n) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.declarations_loop2_loop0,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  rw [host.bounds.declarations_loop2_loop0,get,bind_ok]
  cases ok
  · exact ⟨false,rfl,by simp⟩
  exact ⟨_,rfl,by simp [UScalar.lt_equiv]⟩

theorem requirements (n : graph.Names) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.declarations_loop2_loop1 it n b = .ok (n,c) ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, x.name.val < n.words.val.length) := by
  refine each (fun x : host.Requirement => x.name.val < n.words.val.length) (fun c => (n,c))
    (fun j => host.bounds.declarations_loop2_loop1 j n) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.declarations_loop2_loop1,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  rw [host.bounds.declarations_loop2_loop1,get,bind_ok]
  cases ok
  · exact ⟨false,rfl,by simp⟩
  exact ⟨_,rfl,by simp [UScalar.lt_equiv]⟩

theorem policies (n : graph.Names) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.declarations_loop2 it n b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, Policy n x) := by
  refine each (Policy n) id (fun j => host.bounds.declarations_loop2 j n) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.declarations_loop2,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  rw [host.bounds.declarations_loop2,get,bind_ok]
  cases x with
  | Captured ns os =>
    obtain ⟨c,read,law⟩ := names n (rest_start (alloc.vec.Vec.deref ns)) ok
    cases os with
    | none =>
      exact ⟨c,by simp [core.slice.Slice.iter,read],by simpa [Policy] using law⟩
    | some v =>
      obtain ⟨a,step,more⟩ := requirements n (rest_start (alloc.vec.Vec.deref v)) c
      exact ⟨a,by simp [core.slice.Slice.iter,read,step],by simp [Policy,more,law,and_assoc]⟩
  | _ => exact ⟨ok,rfl,by simp [Policy]⟩

end RustM4.Host.Bounds
