import Proofs.M4.SourceJoinedDepth

/-! A depth retry needs no bound of 300 on the rejected wrapper.
Only reachable cycles matter. Each vertex of an acyclic route occurs
once on that route, even when other paths share its descendants. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {d : Diagram} {p : Part}

private theorem weight {n site} (charge : Charge g .Evaluation none p n site) : n ≤ 4 := by
  cases charge with
  | body | level | rows => decide
  | patterns => exact le_trans (Nat.min_le_right _ _) (by decide)
  | @expr i e =>
    cases e.term with
    | Dot _ _ _ a _ => cases a <;> simp [frames]
    | _ => simp [frames]
  | @head i v =>
    generalize v.val = xs
    cases xs with
    | nil => simp [branch]
    | cons x xs =>
      cases xs with
      | cons => simp [branch]
      | nil => simp [branch]; split <;> decide

private theorem extra (layout : Layout g .Evaluation d) (atPart : p ∈ d.nodes)
    {e : Arc} (hit : e ∈ d.edges p) : d.extra p e.part ≤ 8 := by
  rw [layout.bridges p atPart e hit]
  cases e.part <;> simp [bridge]
  split_ifs <;> decide

/-- The cycle test is confined to the subgraph rooted at the entry. -/
def AcyclicFrom (d : Diagram) (p : Part) :=
  ∀ r, r = p ∨ Descends d p r → ¬Descends d r r

private theorem along (layout : Layout g .Evaluation d)
    (n : Nat) (path : List Part) (atPart : p ∈ d.nodes) (ok : AcyclicFrom d p)
    (unique : path.Nodup) (seen : path ⊆ d.nodes) (prior : ∀ r ∈ path, Descends d r p)
    (left : n + path.length = d.nodes.length) : Below d p (12 * n) := by
  induction n generalizing p path
  all_goals
    have fresh : p ∉ path := fun mem => ok p (.inl rfl) (prior p mem)
    have next : (p :: path).Nodup := List.nodup_cons.mpr ⟨fresh,unique⟩
    have subset : p :: path ⊆ d.nodes := List.cons_subset.mpr ⟨atPart,seen⟩
  case zero =>
    have size := next.length_le_of_subset subset
    simp only [List.length_cons] at size
    omega
  case succ n ih =>
    obtain ⟨_,charge⟩ := layout.charges p atPart none
    have low := weight charge
    refine .node (by omega) (fun e hit => ?_) ?_
    · have := extra layout atPart hit
      omega
    intro e hit
    have more : AcyclicFrom d e.part := by
      rintro r (rfl|step)
      · exact ok _ (.inr (.edge hit))
      exact ok _ (.inr (.through hit step))
    have previous : ∀ r ∈ p :: path, Descends d r e.part := by
      intro r mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact .edge hit
      exact (prior _ old).trans (.edge hit)
    have below := ih (p := e.part) (p :: path) (layout.closed _ atPart _ hit)
      more next subset previous (by simp only [List.length_cons];omega)
    have := extra layout atPart hit
    exact below.raise (by omega)

theorem finite_from (layout : Layout g .Evaluation d) (atPart : p ∈ d.nodes)
    (ok : AcyclicFrom d p) (space : 12 * d.nodes.length < Usize.max) : FiniteDepth g p :=
  ⟨d,_,layout,atPart,along layout _ [] atPart ok .nil (by simp) (by simp) rfl,space⟩

end RustM4.Clauses
