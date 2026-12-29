import Proofs.M4.InstalledLevel
import Relations.M4.FinalHeads

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

def padded (s : scope.Scopes) (g : graph.Graph) :=
  (s.levels,s.order,s.earlier,s.start,s.regions,s.unused,s.sites,s.properties,s.captures,
    s.inferred,s.excluded,s.indexed,s.module_reads,g.nodes,g.patterns)

theorem new_levels (g : graph.Graph) (s : scope.Scopes) {k : Nat}
    (distance : g.bodies.val.length - s.levels.val.length = k) :
    ∃ v, scope.Scopes.extend_loop0 s g = .ok (padded {s with levels := v} g) ∧
      v.val = s.levels.val ++ List.replicate k vacant := by
  induction k generalizing s with
  | zero =>
    have full : ¬s.levels.val.length < g.bodies.val.length := by omega
    refine ⟨s.levels,?_,by simp⟩
    rw [scope.Scopes.extend_loop0]
    simp [full,padded]
  | succ k ih =>
    have short : s.levels.val.length < g.bodies.val.length := by omega
    obtain ⟨v,put,eq⟩ := RustM2.push s.levels vacant (lt_of_lt_of_le short (by simp))
    obtain ⟨w,run,size⟩ := ih {s with levels := v} (by simp [eq];omega)
    refine ⟨w,?_,by simpa [eq,List.replicate_succ] using size⟩
    rw [scope.Scopes.extend_loop0]
    have blank : scope.Level.vacant = .ok vacant := rfl
    simp [short,blank,put,run,padded]

private theorem fill {α β : Type} (f : Vec β → Vec α → Result (Vec β)) (value : β)
    (step : ∀ v target, f v target = (do
      if v.val.length < target.val.length then
        let w ← alloc.vec.Vec.push v value
        f w target
      else .ok v))
    (v : Vec β) (target : Vec α) {k : Nat} (distance : target.val.length - v.val.length = k) :
    ∃ w, f v target = .ok w ∧ w.val = v.val ++ List.replicate k value := by
  induction k generalizing v with
  | zero =>
    have full : ¬v.val.length < target.val.length := by omega
    exact ⟨v,by rw [step];simp [full],by simp⟩
  | succ k ih =>
    have short : v.val.length < target.val.length := by omega
    obtain ⟨u,put,eq⟩ := RustM2.push v value (lt_of_lt_of_le short (by simp))
    obtain ⟨w,run,size⟩ := ih u (by simp [eq];omega)
    exact ⟨w,by rw [step];simp [short,put,run],
      by simp [size,eq,List.replicate_succ]⟩

theorem new_sites (g : graph.Graph) (v : Vec (Option scope.Occurrence)) :
    ∃ w, scope.Scopes.extend_loop1 v g.nodes = .ok w ∧
      w.val = v.val ++ List.replicate (g.nodes.val.length - v.val.length) none := by
  exact fill scope.Scopes.extend_loop1 none (fun v target => by
    rw [scope.Scopes.extend_loop1]
    simp) v g.nodes rfl

theorem new_bits (g : graph.Graph) (v : Vec Bool) :
    ∃ w, scope.Scopes.extend_loop2 v g.patterns = .ok w ∧
      w.val = v.val ++ List.replicate (g.patterns.val.length - v.val.length) false := by
  exact fill scope.Scopes.extend_loop2 false (fun v target => by
    rw [scope.Scopes.extend_loop2]
    simp) v g.patterns rfl

end RustM4.Ownership
