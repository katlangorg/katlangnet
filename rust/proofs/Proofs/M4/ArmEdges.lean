import Proofs.M4.BundleEdges

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {id : graph.Instance} {a : graph.Algorithm}

theorem arm_length (xs : List graph.Arm) : (arms xs).length = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [arms] at ih ⊢;omega

def side (j : Nat) (a : graph.Arm) : Arc :=
  if j % 2 = 0 then bare (.Head a.patterns) else bare (.Body a.body)

theorem arm_index (xs : List graph.Arm) (j : Nat) :
    (arms xs)[j]? = (xs[j/2]?).map (side j) := by
  induction xs generalizing j with
  | nil => simp [arms]
  | cons a xs ih =>
    rcases j with _|(_|j)
    · rfl
    · rfl
    have divide : (j + 2)/2 = j/2 + 1 := by omega
    have same : side (j+2) = side j := by
      funext a
      unfold side
      rw [show (j + 2) % 2 = j % 2 by omega]
    rw [divide,same,List.getElem?_cons_succ]
    exact ih j

theorem clause_edges (get : g.bodies.val[id.val]? = some a) (i : Usize) :
    preflight.edges.clauses g id i = .ok ((arms a.arms.val)[i.val]?) := by
  obtain ⟨j,div,eq⟩ := RustBinder.total (Usize.div_spec i (y := 2#usize) (by simp))
  obtain ⟨k,rem,val⟩ := RustBinder.total (Usize.rem_spec i (y := 2#usize) (by simp))
  rw [preflight.edges.clauses,(Admit.body_iff _ _ _).mpr get,bind_ok]
  simp [div,eq,fetch,arm_index]
  cases a.arms.val[i.val / 2]? with
  | none => rfl
  | some arm => simp [rem,RustM2.eqval,val,side,preflight.edges.one,bare]; split <;> rfl

theorem payload_edges (get : g.bodies.val[id.val]? = some a) (i : Usize) :
    preflight.edges.payload g id i = .ok ((payload a)[i.val]?) := by
  rw [preflight.edges.payload,(Admit.body_iff _ _ _).mpr get,bind_ok,payload]
  cases kind : a.kind
  case Family => exact clause_edges get i
  case Alias =>
    by_cases zero : i = 0#usize
    · simp [zero,preflight.edges.one,rowEdge,bare]
    have pos : 1 ≤ i.val := by have := Ownership.step_one zero;omega
    simp only [ite_eq_right zero]
    rw [List.getElem?_eq_none (by simpa using pos)]
  all_goals rcases i.val with _|(_|_) <;> rfl

end RustM4.Structural
