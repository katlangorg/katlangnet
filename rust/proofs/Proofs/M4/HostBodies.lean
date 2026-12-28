import Proofs.M4.HostMembers

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

def declaration (g : graph.Graph) (count : Usize) (it : Iter graph.Algorithm) :=
  host.bounds.declarations_loop0 it g.levels g.nodes g.rows g.patterns count

set_option maxHeartbeats 1600000 in
theorem bodies (g : graph.Graph) (count : Usize) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, declaration g count it b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, Body g count.val x) := by
  refine each (Body g count.val) id (declaration g count) ?_ ?_ tail b
  · intro j ok done
    rw [declaration,host.bounds.declarations_loop0,exhausted done,bind_ok]
    rfl
  intro j k a ok get
  have finish (x : Bool) (eq : (x = true ∧
        ∀ arm ∈ a.arms.val, arm.body.val < count.val ∧ arm.patterns.val < g.patterns.val.length) ↔
        ok = true ∧ Body g count.val a) :
      ∃ c, Aeneas.Std.bind (host.bounds.declarations_loop0_loop0
        ⟨alloc.vec.Vec.deref a.arms,0⟩ g.patterns count x) (declaration g count k) =
        declaration g count k c ∧ (c = true ↔ ok = true ∧ Body g count.val a) := by
    obtain ⟨c,run,good⟩ := arms g count (rest_start (alloc.vec.Vec.deref a.arms)) x
    exact ⟨c,by rw [run,bind_ok],by rw [←eq];simpa using good⟩
  rw [declaration,host.bounds.declarations_loop0,get,bind_ok]
  cases ok <;> simp [-Bool.forall_bool,-Bool.exists_bool,declaration] at finish
  all_goals cases parent : a.parent <;> cases kind : a.kind <;>
    simp [-Bool.exists_bool,parent,kind,core.slice.Slice.iter,UScalar.lt_equiv,declaration] <;>
    repeat' (split; all_goals simp [-Bool.exists_bool])
  all_goals apply finish
  all_goals simp [Body,parent,kind]
  all_goals first | omega | grind

end RustM4.Host.Bounds
