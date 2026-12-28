import Proofs.M4.DeclarationStep
import Proofs.M4.Architecture

/-! At a first visit the node moves onto the active spine. A repeated
visit consumes no new address. Each cursor carries evidence that the
previous children have already been visited. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {d : Network} {a : Diagram} {xs ys seen finished : List Part}
    {tasks : List Task} {p : Part} {k : Usize}

def trail : List Task → List Part
  | [] => []
  | .More p _ :: ts => p :: trail ts
  | .Enter _ :: ts => trail ts

def Traversed (d : Network) (p : Part) (k : Usize) (seen : List Part) :=
  ∀ i < k.val, ∀ e, (d.children p)[i]? = some e → e.part ∈ seen

inductive Spine (d : Network) (a : Diagram) (seen : List Part) : List Task → Prop where
  | nil : Spine d a seen []
  | more {p k ts} : Traversed d p k seen →
    (∀ q ∈ trail ts, Descends a q p) → Spine d a seen ts →
    Spine d a seen (.More p k :: ts)

def Signed (d : Network) (a : Diagram) (seen : List Part) : List Task → Prop
  | .Enter p :: ts => (∀ q ∈ trail ts, Descends a q p) ∧ Spine d a (seen ++ [p]) ts
  | ts => Spine d a seen ts

structure Progress (d : Network) (a : Diagram) (seen finished : List Part)
    (ts : List Task) : Prop where
  order : Finishes d finished
  owner : seen.Perm (trail ts ++ finished)
  marks : Signed d a seen ts

theorem Spine.grow (s : Spine d a xs tasks) (h : xs ⊆ ys) : Spine d a ys tasks := by
  induction s with
  | nil => exact .nil
  | more used path _ ih => exact .more (fun i lt e get => h (used i lt e get)) path ih

theorem Spine.ready (s : Spine d a seen tasks) : Signed d a seen tasks := by
  cases s with
  | nil => exact Spine.nil
  | more used path rest => exact Spine.more used path rest

theorem Progress.again (v : Progress d a seen finished (.Enter p::tasks))
    (old : p ∈ seen) : Progress d a seen finished tasks := by
  obtain ⟨_,spine⟩ := v.marks
  refine ⟨v.order,v.owner,(spine.grow ?_).ready⟩
  intro r hr
  rcases List.mem_append.mp hr with earlier|last
  · exact earlier
  · cases List.mem_singleton.mp last;exact old

theorem Progress.start (v : Progress d a seen finished (.Enter p::tasks)) :
    Progress d a (seen ++ [p]) finished (.More p 0#usize::tasks) := by
  obtain ⟨path,spine⟩ := v.marks
  refine ⟨v.order,?_,Spine.more ?_ path spine⟩
  · exact (List.perm_append_singleton p seen).trans (v.owner.cons p)
  · intro i lt; simp at lt

theorem Progress.descend (v : Progress d a seen finished (.More p k::tasks))
    {e : Arc} (edge : (d.children p)[k.val]? = some e) (read : e ∈ a.edges p)
    (add : (inc k).val = k.val + 1) :
    Progress d a seen finished (.Enter e.part:: .More p (inc k)::tasks) := by
  have up : Spine d a seen (.More p k::tasks) := v.marks
  cases up with
  | more used path rest =>
    have step : Descends a p e.part := .edge read
    have grow : seen ⊆ seen ++ [e.part] := fun _ h => List.mem_append_left _ h
    refine ⟨v.order,v.owner,?_,Spine.more ?_ path (rest.grow grow)⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|prior
      · exact step
      · exact (path _ prior).trans step
    · intro i lt r get
      by_cases last : i = k.val
      · rw [last,edge] at get
        cases get
        simp
      · exact grow (used i (by omega) _ get)

end RustM4.Admit.Walk
