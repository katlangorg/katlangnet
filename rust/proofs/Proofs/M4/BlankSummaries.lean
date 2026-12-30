import Proofs.M4.RootPromote
import Proofs.M4.FactKeys

/-! Every new summary starts without providers, including summaries
for a pending spread marker and for an inert body. Declaration
recovery must leave these lists and both runtime indexes empty. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

open Ownership.Settlement

variable {f t x y : Facts} {id : graph.Instance}

def Unopened (v : alloc.vec.Vec Summary) := ∀ a ∈ v.val, a.providers.val = []

abbrev Blank (f : Facts) :=
  Unopened f.summaries ∧ f.offers.provided.entries.val = [] ∧ f.offers.answers.entries.val = []

theorem Blank.listed (blank : Blank f) :
    ∀ (i : graph.Instance) a, f.summaries.val[i.val]? = some a → a.providers.val = [] :=
  fun _ _ h => blank.1 _ (List.mem_of_getElem? h)

private theorem summary_empty {g s i a} (run : Summary.new g s i = .ok a) :
    a.providers.val = [] := by
  rw [Summary.new] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run <;> cases Result.ok_injective run <;> rfl
  cases Result.ok_injective run
  rfl

def Parts (g : graph.Graph) :=
  (g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members)

theorem unopened_graph (g : graph.Graph) (s : scope.Scopes) :
    ∀ v, Unopened v → Returns (fun p => Unopened p.1 ∧ p.2 = Parts g) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, Unopened v → Returns (fun p => Unopened p.1 ∧ p.2 = Parts g) (loop v))
  · frame_admissible
  · intro loop ih v h p step
    dsimp only at step
    split at step
    · obtain ⟨a,make,step⟩ := returned step
      obtain ⟨w,add,step⟩ := returned step
      refine ih w ?_ p step
      intro b member
      rw [appended add,List.mem_append,List.mem_singleton] at member
      rcases member with old | rfl
      · exact h b old
      exact summary_empty make
    cases Result.ok_injective step
    exact ⟨h,rfl⟩

theorem unopened (g : graph.Graph) (s : scope.Scopes) :
    ∀ v, Unopened v → Returns (fun p => Unopened p.1) (Facts.extend_loop0 v g s) := by
  intro v h p run
  exact (unopened_graph g s v h p run).1

end RustM4.Lookup.Census
