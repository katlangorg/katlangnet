import Proofs.M4.RootRoutes

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

variable (root : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
  (facts : «structure».Facts) (map : overlay.Map)

theorem value (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Name)
    (r : «structure».Resolution) :
    Preserves root x (exposure.refused.Flow.value x g s atRow n r) := by
  obtain ⟨site,k⟩ := atRow
  unfold exposure.refused.Flow.value
  cases r with
  | Unused => exact opened_name root g s x site k .Unused
  | Missing => exact opened_name root g s x site k .Missing
  | Pending => exact opened_name root g s x site k .Pending
  | Present => exact opened_name root g s x site k .Present
  | Opened i m => exact opened_name root g s x site k (.Opened i m)
  | Ambiguous i => exact opened_name root g s x site k (.Ambiguous i)
  | Direct m => exact reading root x g m k
  | Parameter owner => exact includeNeed root x k ⟨n,owner⟩

theorem byName (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Name) :
    Preserves root x (exposure.refused.Flow.«name» x g s facts atRow n) := by
  unfold exposure.refused.Flow.«name»
  repeat' first | apply value | port_step

theorem written (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Name) :
    Preserves root x (exposure.refused.Flow.written x g s facts atRow n) := by
  unfold exposure.refused.Flow.written
  repeat' first | apply byName | apply reading | port_step

set_option maxHeartbeats 1400000 in
theorem follow (block : Bool) :
    ∀ w x a p last b, Preserves root x
      (exposure.refused.Flow.steps_loop w x g s facts a block p last b) := by
  apply exposure.refused.Flow.steps_loop.fixpoint_induct g s facts block
    (motive := fun loop => ∀ w x a p last b, Preserves root x (loop w x a p last b))
  · frame_admissible
  · intro loop ih w x a p last b
    dsimp only
    repeat' first | apply ih | apply crossing | apply written | apply reading | port_step

set_option maxHeartbeats 1200000 in
theorem steps (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Node)
    (w : walk.Pending graph.Name) :
    Preserves root x (exposure.refused.Flow.steps x g s facts atRow n w) := by
  unfold exposure.refused.Flow.steps
  repeat' first | apply follow | apply value | port_step

set_option maxHeartbeats 1800000 in
theorem targets (id : graph.Instance) :
    ∀ w x, Preserves root x (exposure.refused.Flow.refused_loop w x g s facts id) := by
  apply exposure.refused.Flow.refused_loop.fixpoint_induct g s facts id
    (motive := fun loop => ∀ w x, Preserves root x (loop w x))
  · frame_admissible
  · intro loop ih w x
    dsimp only
    repeat' first | apply ih | apply bundle | apply descend | apply byName | apply steps | port_step

theorem refused (x : Flow) (id : graph.Instance) (n : graph.Node) :
    Preserves root x (exposure.refused.Flow.refused x g s facts id n) := by
  unfold exposure.refused.Flow.refused
  repeat' first | apply targets | port_step

set_option maxHeartbeats 1400000 in
theorem providers (id : graph.Instance) :
    ∀ it x, Preserves root x (exposure.paths.Flow.opens_loop0 it x g s facts map id) := by
  apply exposure.paths.Flow.opens_loop0.fixpoint_induct g s facts map id
    (motive := fun loop => ∀ it x, Preserves root x (loop it x))
  · frame_admissible
  · intro loop ih it x
    dsimp only
    repeat' first | apply ih | apply refused | apply trail | port_step

theorem opens (x : Flow) (id : graph.Instance) :
    Preserves root x (exposure.paths.Flow.opens x g s facts map id) := by
  unfold exposure.paths.Flow.opens
  repeat' first | apply providers | port_step

end RustM4.Access.Root
