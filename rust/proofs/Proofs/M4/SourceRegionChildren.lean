import Proofs.M4.SourceProbe
import Proofs.M4.RegionExact

/-! The region builder reads the original children. A skipped pending
body has no slot in the prefix, so its physical lookup uses list zero.
Every retained child already has a row in the prefix. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules
open HostRules.Regions

variable {g : graph.Graph} {r : Network} {i : graph.Node} {p : Part}
    {xs : List Part} {t : Store}

theorem region_children (reg : Storage g (selected g r) (.Expr i) t xs)
    (present : ∀ q ∈ xs, available g q = true)
    (earlier : ∀ e ∈ (selected g r).children p, e.part ∈ xs) :
    ∀ e ∈ r.children p, ∃ k ns, ReadsAt t e.part k ns ∧
      (∀ a ∈ ns, Used g (selected g r) (.Expr i) a) ∧
      (available g e.part = false → k = 0#usize ∧ ns = []) := by
  intro e edge
  cases h : available g e.part
  · have miss : e.part ∉ xs := fun mem => Bool.noConfusion (h.symm.trans (present _ mem))
    exact ⟨0#usize,[],⟨⟨none,reg.absent _ miss,rfl⟩,reg.zero⟩,by simp,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨k,ns,read,valid⟩ := reg.source _ (earlier e (List.mem_filter.mpr ⟨edge,h⟩))
  exact ⟨k,ns,read,valid,by simp⟩

theorem region_inputs (reg : Storage g (selected g r) (.Expr i) t xs)
    (present : ∀ q ∈ xs, available g q = true)
    (earlier : ∀ e ∈ (selected g r).children p, e.part ∈ xs) (n : graph.Name) :
    Input g (selected g r) t p n ↔ Input g r t p n := by
  constructor
  · rintro (own|⟨e,edge,hit⟩)
    · exact .inl own
    exact .inr ⟨e,(List.mem_filter.mp edge).1,hit⟩
  rintro (own|⟨e,edge,hit⟩)
  · exact .inl own
  refine .inr ⟨e,List.mem_filter.mpr ⟨edge,?_⟩,hit⟩
  obtain ⟨k,ns,read,_,zero⟩ := region_children reg present earlier e edge
  have found := (read.free reg.ok).mp hit
  cases h : available g e.part
  · rw [(zero h).2] at found
    contradiction
  rfl

end RustM4.SourceAdmission
