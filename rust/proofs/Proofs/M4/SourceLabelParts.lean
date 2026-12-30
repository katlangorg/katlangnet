import Proofs.M4.SourceLabelTerms
import Proofs.M4.HeadTotal

/-! Each completed part exposes only fields whose label dependencies
are already fixed. A clause head points to an earlier pattern group.
Branch wiring is read from the body at its address even if the body
itself is still pending. -/

namespace RustM4.SourceAdmission.Labels

open Aeneas.Std katlang_kernel Structural Completion ParentGraph Admit.Walk Written.Keys

variable {g : graph.Graph} {acc : Slice host.Access} {xs : List Part}
    {r : Network} {i : graph.Node}

theorem head_group {q} (active : Active g i r) (fin : Finishes r xs)
    (inside : xs ⊆ r.nodes) (mem : .Head q ∈ xs) : .Patterns q ∈ xs := by
  obtain ⟨_,read,same⟩ := active.direct _ (inside mem)
  cases read
  exact HostRules.finished_below fin _ mem (bare (.Patterns q)) (by simp [same,available,bare])

private theorem patterns_eq {ps : List graph.Pattern} {l m : Written.Keys.Labels}
    (seen : ∀ p ∈ ps, (subgroup p).part ∈ xs)
    (agree : Agree (Addresses g xs) l m) : patternFields l ps = patternFields m ps := by
  have one (p) (hp : p ∈ ps) : slot l p = slot m p := by
    have read := seen p hp
    have group (k) (mem : .Patterns k ∈ xs) : l 2#usize k = m 2#usize k :=
      agree _ _ (.inr (.inr (.inl ⟨rfl,mem⟩)))
    cases h : p.kind <;> simp [slot,h]
    all_goals exact group _ (by simpa [subgroup,h,bare] using read)
  exact Prod.ext (concat_eq fun p hp => congrArg Prod.fst (one p hp))
    (concat_eq fun p hp => congrArg Prod.snd (one p hp))

private theorem body {b : graph.Algorithm} {id : graph.Instance}
    (read : g.bodies.val[id.val]? = some b)
    (code : Coded g acc (Addresses g xs))
    (groups : b.kind = .Family → ∀ arm ∈ b.arms.val, .Patterns arm.patterns ∈ xs) :
    Coded g acc (Addresses g (xs ++ [.Body id])) := by
  have props : Fixed g acc (Addresses g xs) 3#usize id := by
    intro l m _
    simp [description]
  have declared := code.extend props
  by_cases family : b.kind = .Family
  · have branches : Fixed g acc (Addresses g xs) 4#usize id := by
      intro l m agree
      have arms : b.arms.val.flatMap (arm g l) = b.arms.val.flatMap (arm g m) := by
        apply concat_eq
        intro a mem
        have key := agree 2#usize a.patterns (.inr (.inr (.inl ⟨rfl,groups family a mem⟩)))
        simp [arm,key]
      simp [description,read,arms]
    apply (declared.extend (branches.more fun _ _ => Or.inl)).change
    intro t j
    by_cases same : j = id
    · subst j
      simp [Addresses,add,read,family]
      grind
    simp [Addresses,add,same]
  apply declared.change
  intro t j
  by_cases same : j = id
  · subst j
    simp [Addresses,add,read,family]
    grind
  simp [Addresses,add,same]

theorem completed (active : Active g i r) (fin : Finishes r xs)
    (inside : xs ⊆ r.nodes) (acc : Slice host.Access) : Coded g acc (Addresses g xs) := by
  induction fin with
  | start => exact ⟨by simp [Addresses],fun _ _ => 0#usize,by simp [Addresses],by simp [Addresses]⟩
  | @next ys p done prior ih =>
    have prev : ys ⊆ r.nodes := fun _ h => inside (List.mem_append_left _ h)
    have code := ih prev
    obtain ⟨es,read,same⟩ := active.direct p (inside (by simp))
    have under : ∀ e ∈ es, available g e.part → e.part ∈ ys := by
      intro e edge ok
      exact prior e (by rw [same]; exact List.mem_filter.mpr ⟨edge,ok⟩)
    cases read with
    | @expr n x paths get edges =>
      have fixed : Fixed g acc (Addresses g ys) 0#usize n := by
        intro l m agree
        simp [description,get,term_eq edges under agree]
      apply (code.extend fixed).change
      intro t j
      simp [Addresses,add]
      grind
    | @rows r row b get =>
      have fixed : Fixed g acc (Addresses g ys) 1#usize r := by
        intro l m agree
        have eq : row.val.map (l 0#usize) = row.val.map (m 0#usize) := by
          apply List.map_congr_left
          intro n hn
          exact agree _ _ (.inl ⟨rfl,under (rowEdge n) (List.mem_map_of_mem hn) rfl⟩)
        simp [description,get,eq]
      apply (code.extend fixed).change
      intro t j
      simp [Addresses,add,exists_or]
      grind
    | @patterns q ps get =>
      have fixed : Fixed g acc (Addresses g ys) 2#usize q := by
        intro l m agree
        have seen : ∀ p ∈ ps.val, (subgroup p).part ∈ ys :=
          fun p h => under _ (List.mem_map_of_mem h) rfl
        simp [description,get,patterns_eq seen agree]
      apply (code.extend fixed).change
      intro t j
      simp [Addresses,add]
      grind
    | @body id b ms get _ _ =>
      apply body get code
      intro family a mem
      apply head_group active done prev
      apply under (bare (.Head a.patterns)) _ rfl
      have heading : bare (.Head a.patterns) ∈ arms b.arms.val :=
        List.mem_flatMap.mpr ⟨a,mem,by simp⟩
      simp [bodyEdges,contents,payload,family,heading]
    | level | head =>
      apply code.change
      intro t j
      simp [Addresses]

end RustM4.SourceAdmission.Labels
