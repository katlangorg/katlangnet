import Proofs.M4.PortTuple

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

variable (g : graph.Graph) (s : scope.Scopes)
  (facts : «structure».Facts) (map : overlay.Map)

theorem value (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Name)
    (r : «structure».Resolution) :
    Checks g atRow.2 x (exposure.refused.Flow.value x g s atRow n r) := by
  obtain ⟨site,k⟩ := atRow
  unfold exposure.refused.Flow.value
  cases r with
  | Unused => exact Ports.opened_name g s x site k .Unused
  | Missing => exact Ports.opened_name g s x site k .Missing
  | Pending => exact Ports.opened_name g s x site k .Pending
  | Present => exact Ports.opened_name g s x site k .Present
  | Opened i m => exact Ports.opened_name g s x site k (.Opened i m)
  | Ambiguous i => exact Ports.opened_name g s x site k (.Ambiguous i)
  | Direct m => exact Ports.reading x g m k
  | Parameter owner => exact need g x k ⟨n,owner⟩

theorem byName (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Name) :
    Checks g atRow.2 x (exposure.refused.Flow.«name» x g s facts atRow n) := by
  unfold exposure.refused.Flow.«name»
  repeat' first | apply Ports.value | check_step

theorem written (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Name) :
    Checks g atRow.2 x (exposure.refused.Flow.written x g s facts atRow n) := by
  unfold exposure.refused.Flow.written
  repeat' first | apply Ports.byName | apply Ports.reading | check_step

set_option maxHeartbeats 2500000 in
theorem follow (block : Bool) :
    ∀ w x (a : Point) p last b, Sent g a.2 x (fun t : Flow × Point × Bool => t.2.1.2)
      (exposure.refused.Flow.steps_loop w x g s facts a block p last b) := by
  apply exposure.refused.Flow.steps_loop.fixpoint_induct g s facts block
    (motive := fun loop => ∀ w x (a : Point) p last b, Sent g a.2 x (fun t : Flow × Point × Bool => t.2.1.2) (loop w x a p last b))
  · frame_admissible
  · intro loop ih w x a p last b
    dsimp only
    repeat' first
      | apply ih
      | apply Ports.crossing
      | apply Ports.written
      | apply Ports.reading
      | site_step
      | check_step

set_option maxHeartbeats 2400000 in
theorem steps (x : Flow) (atRow : graph.Instance × Slot) (n : graph.Node)
    (w : walk.Pending graph.Name) :
    Checks g atRow.2 x (exposure.refused.Flow.steps x g s facts atRow n w) := by
  unfold exposure.refused.Flow.steps
  refine omitCall ?_
  intro e
  refine omitCall ?_
  intro block
  refine atEnd ?_ ?_
  · cases e.term <;> try exact sent rfl rfl rfl rfl
    refine skipped ?_
    rintro ⟨_,_⟩
    refine skipped ?_
    intro
    exact sent rfl rfl rfl rfl
  rintro y i k ⟨found,loc⟩
  refine omitCall ?_
  intro last
  refine atEnd (Ports.follow g s facts block w y (i,k) loc last false) ?_
  intro z j v used
  refine omitCall ?_
  intro read
  split
  all_goals try exact done rfl rfl rfl
  split
  · refine omitCall ?_
    intro
    split
    · exact Ports.value g s z (j,v) _ found
    · exact done rfl rfl rfl
  exact Ports.value g s z (j,v) _ found

end RustM4.Access.Ports
