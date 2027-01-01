import Proofs.M4.RootSlot

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
  {map : overlay.Map} {id : graph.Instance} {f z : Flow} {nodes : List graph.Node}
  {it : Iter graph.Node} {slots : List Slot}

def Scans (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (n : graph.Node) (k : Slot) : Prop :=
  ∃ x y : Flow, x.row_slots.val.getLast? = some k ∧ Attached id x k ∧
    exposure.collect.Flow.expression x g s facts map (id,k) n = .ok y

/-- Only the frame of expression collection. The caller does not supply
a position, slot, root requirement or result of expression collection. -/
def Fields (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) : Prop :=
  ∀ x y k n, exposure.collect.Flow.expression x g s facts map (id,k) n = .ok y →
    Keeps id x y

structure Tour (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (f z : Flow)
    (nodes : List graph.Node) (slots : List Slot) : Prop where
  prior : Retains id f z
  appended : z.row_slots.val = f.row_slots.val ++ slots
  unique : slots.Nodup
  after : ∀ i ∈ slots, f.sets.val.length ≤ i.val
  attached : ∀ i ∈ slots, Attached id z i
  called : List.Forall₂ (Scans g s facts map id) nodes slots

theorem tour (fields : Fields g s facts map id) (tail : Rest it nodes)
    (done : exposure.collect.Flow.body_loop15 it f g s facts map id (some id) id = .ok z) :
    Recorded f z ∧ (z.clock.failure = none → ∃ slots, Tour g s facts map id f z nodes slots) := by
  induction nodes generalizing it f with
  | nil =>
    rw [exposure.collect.Flow.body_loop15,exhausted tail] at done
    simp only [bind_ok,uncurry_apply_pair] at done
    cases Result.ok_injective done
    exact ⟨.refl _,fun _ => ⟨[],(Keeps.same id _).toRetains,by simp,.nil,by simp,by simp,.nil⟩⟩
  | cons n ns ih =>
    obtain ⟨j,next,rest⟩ := more tail
    rw [exposure.collect.Flow.body_loop15,next] at done
    simp only [bind_ok,uncurry_apply_pair,↓reduceIte] at done
    obtain ⟨⟨x,k⟩,atRow,done⟩ := returned done
    have actual : install f id = .ok (x,k) := atRow
    obtain ⟨y,call,done⟩ := returned done
    obtain ⟨tailSteps,tailRows⟩ := ih rest done
    obtain ⟨headStep,headRow⟩ := installed actual
    have stays := fields x y k n call
    have later := stays.recorded.trans tailSteps
    refine ⟨headStep.trans later,fun clear => ?_⟩
    obtain ⟨ks,t⟩ := tailRows clear
    obtain ⟨first,fresh,port,push⟩ := headRow (later clear).1
    have strict : k.val < y.sets.val.length :=
      lt_of_lt_of_le (List.getElem?_eq_some_iff.mp port.choose_spec.1).choose stays.size
    have free : k ∉ ks := fun seen => Nat.not_le_of_lt strict (t.after _ seen)
    refine ⟨k::ks,(first.trans stays.toRetains).trans t.prior,?_,List.nodup_cons.mpr
      ⟨free,t.unique⟩,?_,?_,.cons ⟨x,y,by simp [push],port,call⟩ t.called⟩
    · simp [t.appended,stays.order,push]
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact le_of_eq fresh.symm
      · exact le_trans (le_trans first.size stays.size) (t.after i later)
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact t.prior.ports _ (stays.ports _ port)
      · exact t.attached _ later

end RustM4.Access.Root
