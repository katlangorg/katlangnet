import Proofs.M4.StoredHandles
import Relations.M4.SourceAdmission

/-! Preflight inspects the full graph. The declaration walk encounters
a pending body and skips it without recording that body or descending
into it. Removing those visits preserves encounter order and sharing. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

variable {g : graph.Graph} {r : Network} {i : graph.Node}

def selected (g : graph.Graph) (r : Network) : Network :=
  ⟨r.nodes.filter (available g), fun p => (r.children p).filter (fun e => available g e.part)⟩

def stopped (g : graph.Graph) (r : Network) : Network :=
  ⟨r.nodes,fun p => if available g p then r.children p else []⟩

private theorem next (p : Part) :
    destinations (selected g r) p = (destinations r p).filter (available g) := by
  simp [destinations,selected,List.filter_map,Function.comp_def]

theorem retain_tour {seen xs ys}
    (tour : Tour (stopped g r) seen xs ys) :
    Tour (selected g r) (seen.filter (available g)) (xs.filter (available g))
      (ys.filter (available g)) := by
  induction tour with
  | halt => exact .halt
  | @skip p prior tail out mem _ ih =>
    cases ok : available g p
    · simpa only [List.filter_cons,ok,Bool.false_eq_true,↓reduceIte] using ih
    simp only [List.filter_cons,ok,↓reduceIte]
    exact .skip (List.mem_filter.mpr ⟨mem,ok⟩) ih
  | @enter p prior tail out fresh _ ih =>
    cases ok : available g p
    · simp [destinations,stopped,ok] at ih
      simpa [ok] using ih
    simp only [List.filter_cons,ok,↓reduceIte]
    refine .enter (fun mem => fresh (List.mem_filter.mp mem).1) ?_
    have visit : destinations (stopped g r) p = destinations r p := by
      simp [destinations,stopped,ok]
    rw [next]
    simpa [visit,ok,List.filter_append] using ih

/-- Construct the filtered graph in declaration order from preflight
edges. There is no assumption about the absence of pending branches. -/
theorem network (desc : Describes g r) (start : .Expr i ∈ r.nodes) :
    ∃ full : Network, full.nodes = r.nodes ∧ Active g i (selected g full) ∧
      (∀ p ∈ r.nodes, Children g true p (full.children p) ∧
        (full.children p).Perm (r.children p)) ∧
      (∀ p ∈ r.nodes, (full.children p).length ≤ Usize.max) ∧
      ∀ p ∈ r.nodes, ∀ e ∈ full.children p, e.part ∈ r.nodes := by
  classical
  have each (p : Part) : ∃ xs, p ∈ r.nodes →
      Children g true p xs ∧ xs.Perm (r.children p) := by
    by_cases inside : p ∈ r.nodes
    · obtain ⟨xs,read⟩ := Host.Storage.parent_last (desc.read p inside)
      exact ⟨xs,fun _ => read⟩
    exact ⟨[],fun hit => (inside hit).elim⟩
  choose arcs order using each
  have closed : ∀ p ∈ r.nodes, ∀ e ∈ arcs p, e.part ∈ r.nodes :=
    fun p h e mem => desc.closed p h e ((order p h).2.mem_iff.mp mem)
  refine ⟨⟨r.nodes,arcs⟩,rfl,⟨?_,?_,?_⟩,order,?_,closed⟩
  · exact List.mem_filter.mpr ⟨start,rfl⟩
  · intro p mem
    exact ⟨_,(order p (List.mem_filter.mp mem).1).1,rfl⟩
  · intro p mem e hit
    obtain ⟨edge,live⟩ := List.mem_filter.mp hit
    exact List.mem_filter.mpr ⟨closed p (List.mem_filter.mp mem).1 e edge,live⟩
  intro p h
  exact (order p h).2.length_eq.le.trans (desc.bounded p h)

end RustM4.SourceAdmission
