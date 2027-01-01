import Proofs.M4.PortOpen
import Proofs.M4.BodyFrame

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root RustM2
open exposure.collect.Flow hiding parameter expression descend bundle

variable {g : graph.Graph} (s : scope.Scopes) (facts : «structure».Facts) (map : overlay.Map)
  {id : graph.Instance}

private theorem choose (atSite : id.val < g.bodies.val.length) (b : Bool) (x : Flow) :
    Sent g id x (fun p : Flow × Slot => p.2)
      (if b then install x id else .ok (x,id)) := by
  intro p h safe valid
  cases b with
  | false =>
    cases Result.ok_injective h
    exact ⟨same safe rfl rfl rfl,valid⟩
  | true =>
    simp only [↓reduceIte,install] at h
    obtain ⟨⟨paid,m⟩,_,h⟩ := returned h
    have time : Progress g x {x with clock := m} := same safe rfl rfl rfl
    simp only [uncurry_apply_pair] at h
    cases paid
    ·
      simp only [Bool.false_eq_true,↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨time,valid⟩
    rw [ite_eq_left rfl] at h
    obtain ⟨⟨k,y⟩,create,h⟩ := returned h
    obtain ⟨v,_,h⟩ := returned h
    obtain ⟨z,edge,h⟩ := returned h
    cases Result.ok_injective h
    obtain ⟨new,loc⟩ := allocate time.safe (by
      change id.val < x.levels.links.val.length
      rwa [safe.length]) create
    have rows : Progress g y {y with row_slots := v} := same new.safe rfl rfl rfl
    have add := edgeTo g _ k id z edge rows.safe (new.keep valid)
    exact ⟨time.thenDo (new.thenDo (rows.thenDo add)),add.keep loc⟩

private theorem rows (atSite : id.val < g.bodies.val.length) :
    ∀ it x r, Checks g id x (body_loop0 it x g s facts map id r id) := by
  apply body_loop0.fixpoint_induct g s facts map id id
    (motive := fun loop => ∀ it x r, Checks g id x (loop it x r))
  · frame_admissible
  · intro step ih it x r z call safe valid
    dsimp only at call
    obtain ⟨⟨o,j⟩,_,call⟩ := returned call
    cases o with
    | none => cases Result.ok_injective call; exact same safe rfl rfl rfl
    | some n =>
      obtain ⟨⟨next,it',b⟩,_,call⟩ := returned call
      obtain ⟨⟨a,k⟩,pick,call⟩ := returned call
      obtain ⟨y,read,call⟩ := returned call
      obtain ⟨move,key⟩ := choose atSite b x (a,k) pick safe valid
      have growth := Ports.expression s facts map atSite n y read move.safe key
      have now := move.thenDo growth
      exact now.thenDo (ih it' y next z call now.safe (now.keep valid))

private theorem arms (g : graph.Graph) (id : Slot) :
    ∀ it x, Checks g id x (body_loop3 it x id) := by
  apply body_loop3.fixpoint_induct id
    (motive := fun loop => ∀ it x, Checks g id x (loop it x))
  · frame_admissible
  · intro loop ih it x
    dsimp only
    repeat' first | apply ih | check_step

theorem body (x : Flow) (r : Option graph.Instance) :
    Checks g id x (exposure.collect.Flow.body x g s facts map id r) := by
  refine body_frame (P := Checks g id) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro α y m k h out call
    obtain ⟨a,step,tail⟩ := returned call
    exact h a step out tail
  · exact fun a b => compose a b
  · exact fun _ => done rfl rfl rfl
  · exact fun y m => Ports.reading y g m id
  · exact fun _ lt => Ports.opens s facts map lt
  · exact fun y it lt => rows s facts map lt it y r
  · exact fun y it => arms g id it y
  · exact fun _ n lt => Ports.expression s facts map lt n
  · exact fun y n => Ports.reference g s facts map y id n

end RustM4.Access.Ports
