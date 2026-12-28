import Proofs.M4.HostTerms
import Proofs.M4.HostLinks

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

theorem expressions (g : graph.Graph) (count : Usize) {it xs}
    (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.valid_loop0 it g.levels g.next_identity g.names g.nodes g.rows g.links
      g.patterns g.bodies g.members count b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, Term g count.val x.term ∧ Located x.site) := by
  refine each (fun x : graph.Expression => Term g count.val x.term ∧ Located x.site) id
    (fun j => host.bounds.valid_loop0 j g.levels g.next_identity g.names g.nodes g.rows g.links
      g.patterns g.bodies g.members count) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.valid_loop0,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  obtain ⟨y,read,law⟩ := expression g count x.term
  obtain ⟨z,site,present⟩ := located x.site
  rw [host.bounds.valid_loop0,get,bind_ok]
  refine ⟨ok && y && z,?_,by simp [law,present,and_assoc]⟩
  cases ok <;> cases y <;> simp [read,site]

end RustM4.Host.Bounds
