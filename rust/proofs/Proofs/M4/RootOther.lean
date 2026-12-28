import Proofs.M4.RootOpens
import Proofs.M4.BodyFrame
import Proofs.M4.RootBody

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2
open exposure.collect.Flow hiding parameter expression descend bundle

variable (root : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
  (facts : «structure».Facts) (map : overlay.Map)

private theorem ordinary (id : graph.Instance) (other : root ≠ id) (reader : Slot)
    (it : Iter graph.Node) (x : Flow) :
    Preserves root x (body_loop0 it x g s facts map id (some root) reader) := by
  suffices ∀ ns, Rest it ns →
      Preserves root x (body_loop0 it x g s facts map id (some root) reader) from this _ rfl
  intro ns
  induction ns generalizing it x with
  | nil =>
    intro tail
    rw [body_loop0,exhausted tail]
    simp only [bind_ok,uncurry_apply_pair]
    exact finish x (Stays.self root x)
  | cons n ns ih =>
    intro tail
    obtain ⟨j,next,rest⟩ := more tail
    rw [body_loop0,next]
    simp only [bind_ok,uncurry_apply_pair,ite_eq_right other,Bool.false_eq_true,ite_false]
    exact chain (expression root g s facts map x (id,reader) n) (fun y => ih j y rest)

private theorem family (k : Slot) (it : Iter graph.Arm) (x : Flow) :
    Preserves root x (body_loop3 it x k) := by
  suffices ∀ arms, Rest it arms → Preserves root x (body_loop3 it x k) from this _ rfl
  intro arms
  induction arms generalizing it x with
  | nil =>
    intro tail
    rw [body_loop3,exhausted tail]
    simp only [bind_ok,uncurry_apply_pair]
    exact finish x (Stays.self root x)
  | cons a xs ih =>
    intro tail
    obtain ⟨j,next,rest⟩ := more tail
    rw [body_loop3,next]
    simp only [bind_ok,uncurry_apply_pair]
    exact chain (connect root x a.body k) (fun y => ih j y rest)

theorem other_body (id : graph.Instance) (other : root ≠ id) (x : Flow) :
    Preserves root x (exposure.collect.Flow.body x g s facts map id (some root)) := by
  refine body_frame (P := fun y r => Preserves root y r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro α y m k h out call
    obtain ⟨a,step,tail⟩ := returned call
    exact h a step out tail
  · exact fun a b => chain a b
  · exact fun a => finish a (.self _ _)
  · exact fun y m => reading root y g m id
  · exact fun y _ => opens root g s facts map y id
  · exact fun y it _ => ordinary root g s facts map id other id it y
  · exact fun y it => family root id it y
  · exact fun y n _ => expression root g s facts map y (id,id) n
  · exact fun y n => reference root g s facts map y id n

end RustM4.Access.Root
