import Proofs.M4.HostFold

namespace RustM4.Host.Bounds

open Aeneas.Std katlang_kernel RustM2

theorem arms (g : graph.Graph) (count : Usize) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.declarations_loop0_loop0 it g.patterns count b = .ok c ∧
      (c = true ↔ b = true ∧ ∀ x ∈ xs, x.body.val < count.val ∧
        x.patterns.val < g.patterns.val.length) := by
  refine each (fun x : graph.Arm => x.body.val < count.val ∧
    x.patterns.val < g.patterns.val.length) id
    (fun j => host.bounds.declarations_loop0_loop0 j g.patterns count) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.declarations_loop0_loop0,exhausted done,bind_ok]
    rfl
  intro j k x ok get
  rw [host.bounds.declarations_loop0_loop0,get,bind_ok]
  cases ok
  · exact ⟨false,rfl,by simp⟩
  simp [-Bool.exists_bool,UScalar.lt_equiv]
  split <;> exact ⟨_,rfl,by simp_all⟩

theorem members (n : graph.Names) (count : Usize) {it xs} (tail : Rest it xs) (b : Bool) :
    ∃ c, host.bounds.declarations_loop1 it n count b = .ok (n,c) ∧
      (c = true ↔ b = true ∧ ∀ m ∈ xs,
        m.name.val < n.words.val.length ∧ m.body.val < count.val ∧ Located m.site) := by
  refine each (fun m : graph.Property => m.name.val < n.words.val.length ∧
      m.body.val < count.val ∧ Located m.site)
    (fun c => (n,c)) (fun j => host.bounds.declarations_loop1 j n count) ?_ ?_ tail b
  · intro j ok done
    rw [host.bounds.declarations_loop1,exhausted done,bind_ok]
    rfl
  intro j k m ok get
  obtain ⟨z,site,present⟩ := located m.site
  rw [host.bounds.declarations_loop1,get,bind_ok]
  cases ok
  · exact ⟨false,rfl,by simp⟩
  simp [-Bool.exists_bool,UScalar.lt_equiv,site]
  split_ifs <;> exact ⟨_,rfl,by simp_all⟩

end RustM4.Host.Bounds
