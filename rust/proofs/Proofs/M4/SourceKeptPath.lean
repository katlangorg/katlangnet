import Proofs.M4.SourcePendingChecks

/-! The validator retains only marked owners on a lexical path.
The claim survives a module reset, child descent and the cut performed
by a region lookup. Marking is enough to recover submission, including
when a skipped body shares descendants with an active one. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children)

def KeptPath (keep : graph.Instance → Bool) (p : Path) := ∀ j ∈ p, keep j = true

section Owners

variable {keep : graph.Instance → Bool} {p q : Path} {g : graph.Graph} {i : graph.Instance}

theorem KeptPath.reset (known : KeptPath keep p) : KeptPath keep (outside g i p) := by
  unfold outside
  split
  · simp [KeptPath]
  exact known

theorem KeptPath.extend (known : KeptPath keep p) : KeptPath keep (inside g keep i p) := by
  unfold inside
  split
  · rename_i hit
    intro j mem
    rcases List.mem_cons.mp mem with rfl|prior
    · exact hit
    exact (known.reset (g := g) (i := i)) _ prior
  exact known.reset

theorem KeptPath.cut {reads} (known : KeptPath keep p) (take : Regions.Cut g reads p q) :
    KeptPath keep q := by
  induction take with
  | empty | keep => exact known
  | drop _ _ ih => exact ih (fun i h => known i (List.mem_cons_of_mem _ h))

private theorem around {x} (walk : Around g keep x p) : KeptPath keep p := by
  induction walk with
  | root => simp [KeptPath]
  | level _ _ _ ih => exact ih.extend

private theorem below_path {names n arcs f} (known : KeptPath keep p)
    (mem : f ∈ HostRules.below p names n arcs) : KeptPath keep f.path := by
  obtain ⟨index,get⟩ := List.mem_iff_getElem?.mp mem
  rw [HostRules.below,List.getElem?_mapIdx] at get
  obtain ⟨edge,_,eq⟩ := Option.map_eq_some_iff.mp get
  cases eq
  exact known

theorem KeptPath.child {f : Frame} {children : List Frame} {c : Frame} (known : KeptPath keep f.path)
    (step : HostRules.Below g keep f children) (mem : c ∈ children) :
    KeptPath keep c.path := by
  cases step with
  | @body id _ _ _ _ _ => exact below_path (known.extend (g := g) (i := id)) mem
  | waiting =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp [KeptPath]
  | level _ _ _ _ context => exact below_path (around context) mem
  | expr | rows => exact below_path known mem
  | head | patterns => contradiction

theorem KeptPath.lexical_owner {n place} (known : KeptPath keep p)
    (step : lexical g n p = some place) : KeptPath keep place.path := by
  induction p with
  | nil => simp [lexical] at step
  | cons j xs ih =>
    rw [lexical] at step
    cases hit : declared g j n with
    | none =>
      rw [hit] at step
      exact ih (fun a h => known a (List.mem_cons_of_mem _ h)) step
    | some =>
      rw [hit] at step
      cases Option.some.inj step
      exact known

theorem KeptPath.members {x y : Place} {ns} (known : KeptPath keep x.path)
    (step : follow g keep ns x = some y) : KeptPath keep y.path := by
  induction ns generalizing x with
  | nil =>
    cases Option.some.inj step
    exact known
  | cons n ns ih =>
    rw [follow,member] at step
    cases hit : declared g x.id n with
    | none => simp [hit] at step
    | some j =>
      simp only [hit,Option.map_some,Option.bind_some] at step
      exact ih (x := ⟨j,inside g keep x.id x.path⟩) known.extend step

end Owners

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

theorem path_submitted {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    {keep : graph.Instance → Bool} (marks : Listing s keep) {p : Path}
    (known : KeptPath keep p) : ∀ j ∈ p, Submitted g (selected g r) (.Expr i) j := by
  have marked := source_selection facts bounds layout start depth active nodes edges scan keep marks.marks
  exact fun j mem => ((marked j).mp (known j mem)).1

end RustM4.SourceAdmission
