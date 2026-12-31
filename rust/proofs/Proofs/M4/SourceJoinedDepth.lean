import Proofs.M4.SourceHigherDepth
import Proofs.M4.BudgetRoutes

/-! A depth refusal may be placed at the selected clause. The second
pass measures the whole wrapper and the copy separately, then checks
the copy against the remaining depth. Neither measurement needs a
bound of 300. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural

def FiniteDepth (g : graph.Graph) (p : preflight.Part) :=
  ∃ d n, Layout g .Evaluation d ∧ p ∈ d.nodes ∧ Below d p n ∧ n < Usize.max

variable {g : graph.Graph} {p : preflight.Part} {i : graph.Instance}

theorem FiniteDepth.height (finite : FiniteDepth g p) :
    ∃ h, preflight.check g p core.num.Usize.MAX .Evaluation = .ok (.Ok h) := by
  obtain ⟨d,n,layout,atPart,tree,bound⟩ := finite
  let k := Usize.ofNatCore n (by simp [Usize.max,Usize.numBits] at bound ⊢; omega)
  obtain ⟨h,run⟩ := (check_iff (limit := k) layout atPart bound).mpr tree
  exact ⟨h,maximal_check run⟩

private theorem placed (err : preflight.Rejection) (site : Option graph.Site) :
    ∃ r, preflight.placed err preflight.MAX_DEPTH site = .ok r := by
  cases err with
  | Cycle s => cases s <;> exact ⟨_,rfl⟩
  | Depth _ s => cases s <;> exact ⟨_,rfl⟩

theorem joined_depth (whole : FiniteDepth g p) (inside : FiniteDepth g (.Body i))
    (site : Option graph.Site) :
    ∃ refusal, preflight.joined g p i site = .ok refusal := by
  obtain ⟨h,outer⟩ := whole.height
  obtain ⟨k,inner⟩ := inside.height
  let available := core.num.Usize.saturating_sub preflight.MAX_DEPTH
    (core.num.Usize.saturating_sub h k)
  have bound : available.val < Usize.max := by
    have := standard.2.2.1
    rw [show available.val = _ from RustM3.sub_val _ _]
    omega
  obtain ⟨d,_,layout,atBody,_,_⟩ := inside
  simp only [preflight.joined,outer,inner,bind_ok,lift]
  rcases budget (limit := available) layout atBody bound with
    ⟨_,pass,_⟩ | ⟨err,fail,_⟩
  · dsimp only [available] at pass
    rw [pass,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨_,adjust⟩ := placed err site
  dsimp only [available] at fail
  simp only [fail,bind_ok,adjust]
  exact ⟨_,rfl⟩

end RustM4.Clauses
