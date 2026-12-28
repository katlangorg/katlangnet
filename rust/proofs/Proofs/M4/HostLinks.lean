import Proofs.M4.HostFold

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

variable {v : Vec graph.Expression}

theorem nodes {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.valid_loop1_loop0 it v b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, x.val < v.val.length) := by
  refine each (fun x : graph.Node => x.val < v.val.length) id
    (fun j => host.bounds.valid_loop1_loop0 j v) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.valid_loop1_loop0,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  rw [host.bounds.valid_loop1_loop0,get,bind_ok]
  cases ok
  · exact ⟨false,rfl,by simp⟩
  exact ⟨_,rfl,by simp [UScalar.lt_equiv]⟩

theorem rows {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.valid_loop1 it v b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ r ∈ xs, ∀ x ∈ r.val, x.val < v.val.length) := by
  refine each (fun r : Vec graph.Node => ∀ x ∈ r.val, x.val < v.val.length) id
    (fun j => host.bounds.valid_loop1 j v) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.valid_loop1,exhausted done,bind_ok]
    rfl
  intro j k r ok get
  obtain ⟨c,run,good⟩ := nodes (v := v) (rest_start (alloc.vec.Vec.deref r)) ok
  refine ⟨c,?_,by simpa using good⟩
  rw [host.bounds.valid_loop1,get,bind_ok]
  simp [core.slice.Slice.iter,run]

theorem links {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.valid_loop2_loop0 it v b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, x.operand.val < v.val.length) := by
  refine each (fun x : graph.Link => x.operand.val < v.val.length) id
    (fun j => host.bounds.valid_loop2_loop0 j v) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.valid_loop2_loop0,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  rw [host.bounds.valid_loop2_loop0,get,bind_ok]
  cases ok
  · exact ⟨false,rfl,by simp⟩
  exact ⟨_,rfl,by simp [UScalar.lt_equiv]⟩

theorem chains {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.valid_loop2 it v b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ r ∈ xs, ∀ x ∈ r.val, x.operand.val < v.val.length) := by
  refine each (fun r : Vec graph.Link => ∀ x ∈ r.val, x.operand.val < v.val.length) id
    (fun j => host.bounds.valid_loop2 j v) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.valid_loop2,exhausted done,bind_ok]
    rfl
  intro j k r ok get
  obtain ⟨c,run,good⟩ := links (v := v) (rest_start (alloc.vec.Vec.deref r)) ok
  refine ⟨c,?_,by simpa using good⟩
  rw [host.bounds.valid_loop2,get,bind_ok]
  simp [core.slice.Slice.iter,run]

end RustM4.Host.Bounds
