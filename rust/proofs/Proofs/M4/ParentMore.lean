import Proofs.M4.ParentEnter
import Proofs.M4.AllChildren

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural Ownership

variable {g : graph.Graph} {d : Network} {p : Part} {seen : List Part}

variable {w : Work} {xs : List Task} {k : Usize}

theorem stop (stack : Stack w (.More p k::xs))
    (endAt : preflight.edges.child g p k false = .ok none) (v : Found) (i : Marks) :
    ∃ t, walkFrom g w v i = walkFrom g t v i ∧ Stack t xs := by
  obtain ⟨t,take,tail⟩ := Stack.pop stack
  refine ⟨t,?_,tail⟩
  rw [walkFrom,admission.order.parents_loop,take,bind_ok]
  simp [endAt,walkFrom]

def inc (k : Usize) := core.num.Usize.saturating_add k 1#usize

theorem push {e : Arc} (stack : Stack w (.More p k::xs))
    (edge : preflight.edges.child g p k false = .ok (some e))
    (room : xs.length + 2 ≤ Usize.max) (v : Found) (i : Marks) :
    ∃ t, walkFrom g w v i = walkFrom g t v i ∧ Stack t (.Enter e.part::.More p (inc k)::xs) := by
  obtain ⟨s,take,tail⟩ := Stack.pop stack
  obtain ⟨a,again,more⟩ := Stack.push tail (.More p (inc k)) (by omega)
  obtain ⟨t,add,all⟩ := Stack.push more (.Enter e.part) (by simp;omega)
  refine ⟨t,?_,all⟩
  rw [walkFrom,admission.order.parents_loop,take,bind_ok]
  unfold inc at again
  simp [edge,lift,again,add,walkFrom]

theorem further {e : Arc} {a : List Arc} (edge : a[k.val]? = some e)
    (bound : a.length ≤ Usize.max) :
    (inc k).val = k.val + 1 ∧ a.drop k.val = e :: a.drop (inc k).val ∧ k.val < a.length := by
  obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp edge
  have next : (inc k).val = k.val + 1 := by simp [inc,saturated];omega
  exact ⟨next,by rw [List.drop_eq_getElem_cons inside,next,eq],inside⟩

end RustM4.ParentGraph
