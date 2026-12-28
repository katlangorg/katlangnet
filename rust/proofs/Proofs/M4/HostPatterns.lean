import Proofs.M4.HostFold

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

theorem group (g : graph.Graph) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.patterns_loop0_loop0 it g.names g.patterns b = .ok (g.names,c) ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, Pattern g x) := by
  refine each (Pattern g) (fun c => (g.names,c))
    (fun j => host.bounds.patterns_loop0_loop0 j g.names g.patterns) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.patterns_loop0_loop0,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  obtain ⟨z,site,present⟩ := located x.written
  rw [host.bounds.patterns_loop0_loop0,get,bind_ok]
  cases kind : x.kind <;> cases ok <;>
    simp [-Bool.exists_bool,kind,host.bounds.fits,UScalar.lt_equiv,Pattern,site,←present] <;>
    split <;> exact ⟨_,rfl,by simp_all⟩

theorem groups (g : graph.Graph) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.patterns_loop0 it g.names g.patterns b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ ps ∈ xs, ∀ x ∈ ps.val, Pattern g x) := by
  refine each (fun ps : Vec graph.Pattern => ∀ x ∈ ps.val, Pattern g x) id
    (fun j => host.bounds.patterns_loop0 j g.names g.patterns) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.patterns_loop0,exhausted done,bind_ok]
    rfl
  intro j k r ok get
  obtain ⟨c,run,good⟩ := group g (rest_start (alloc.vec.Vec.deref r)) ok
  refine ⟨c,?_,by simpa using good⟩
  rw [host.bounds.patterns_loop0,get,bind_ok]
  simp [core.slice.Slice.iter,run]

theorem patterns (g : graph.Graph) :
    ∃ c, host.bounds.patterns g = .ok c ∧
      (c = true ↔ ∀ ps ∈ g.patterns.val, ∀ x ∈ ps.val, Pattern g x) := by
  simpa [host.bounds.patterns,core.slice.Slice.iter] using
    groups g (rest_start (alloc.vec.Vec.deref g.patterns)) true

end RustM4.Host.Bounds
