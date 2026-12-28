import Proofs.M4.Discharged
import Proofs.M4.RefusalSite

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {c : Inspection} {w : Walk} {path : Trail} {xs : Jobs} {p : Part} {cost : Path}

theorem Below.first {d : Diagram} {n} (h : Below d p n) : d.weight p ≤ n := by
  cases h with | node fit => exact fit

theorem Memo.height {d : Diagram} (m : Memo d w path) (h : Usize) :
    Memo d {w with height := h} path :=
  ⟨⟨m.ok.length,m.ok.bounds,m.ok.distinct⟩,m.index,m.registered,m.active,m.exactAt⟩

theorem vertex_step (v : Vertex c w path xs p cost) :
    Finished c w path xs p cost.prior.val cost.nearest none ∨
    ∃ t f, run w c.graph = run t c.graph ∧ Extends w t ∧
      w.heights.val.length < t.heights.val.length ∧
      f.part = p ∧ Inspecting c t path xs f cost.prior.val ∧
      ∀ result, Trace c t path p cost.prior.val f.path.nearest (pending c f) result →
        Trace c w path p cost.prior.val cost.nearest none result := by
  obtain ⟨work,tail,step⟩ := visit v.stack v.valid.clean c.graph
  let z := {w with work}
  have memo : Memo c.parts z path := v.valid.memo.work work
  obtain ⟨s,charge⟩ := c.valid.charges p v.atNode cost.nearest
  have mode : z.profile = c.profile := v.valid.mode
  have cap : z.limit = c.limit := v.valid.cap
  have clean : z.failure = none := v.valid.clean
  have original := charge
  rw [←mode] at charge
  by_cases seen : ∃ i, At z p i
  · left
    obtain ⟨i,hit⟩ := seen
    have haveSlot := memo.ok.bounds _ _ _ hit
    have m : Measured z p z.heights.val[i.val] := ⟨i,hit,List.getElem?_eq_getElem haveSlot⟩
    have layout : Layout c.graph z.profile c.parts := by rw [mode]; exact c.valid
    obtain ⟨err,whereAt,located⟩ := refusal_total layout memo v.atNode cost
    have answer : Revisit c.graph c.profile c.parts c.limit (reached w) path p
        cost.prior.val cost.nearest err := by
      rw [←mode,←cap]
      exact located
    cases opt : z.heights.val[i.val] with
    | none =>
      rw [opt] at m
      refine .inl ⟨err,step _ (active (path := cost) memo.index m charge whereAt),?_,
        .repeatFault ⟨i,hit⟩ (.inl (memo.exactAt p none m)) answer⟩
      rintro ⟨_,h,_⟩
      exact h.no_cycle (v.below _ (memo.exactAt p none m))
    | some h =>
      rw [opt] at m
      have exactH : ExactHeight c.parts p h.val := memo.exactAt p _ m
      have push := reused (path := cost) memo.index m charge whereAt
      by_cases fits : cost.prior.val + h.val ≤ z.limit.val
      · rw [ite_eq_left fits] at push
        refine .inr ⟨{z with height := h},?_,tail,⟨memo.height h,mode,cap,clean⟩,
          ⟨Nat.le_refl _,fun _ _ h => h⟩,exactH,by rwa [cap] at fits,
          .reuse ⟨i,hit⟩ (memo.closedAt m) exactH (by rwa [cap] at fits)⟩
        rw [step _ push]
        simp [resume,clean]
      rw [ite_eq_right fits] at push
      refine .inl ⟨err,step _ push,?_,.repeatFault ⟨i,hit⟩
        (.inr ⟨_,exactH,by rw [←cap]; omega⟩) answer⟩
      rintro ⟨n,h',under⟩
      rw [cap] at fits
      exact fits (le_trans (Nat.add_le_add_left (exactH.least _ h') _) under)
  have size := limit_space (c := c) memo
  have enough : xs.length ≤ z.heights.val.length := v.width
  by_cases fits : cost.prior.val + c.parts.weight p ≤ z.limit.val
  · right
    obtain ⟨t,a,b,go,add,weigh,stack,failure,profile,limit,index,append,ok,_,_,update⟩ :=
      discovered (path := cost) memo.index memo.ok tail (by omega) (by omega) seen charge fits
    have nextMemo := enroll memo v.atNode seen ok index append update
    have grew : t.heights.val.length = z.heights.val.length + 1 := by simp [append]
    have clear := failure.trans clean
    refine ⟨t,start p s z a b,?_,⟨Nat.le_of_lt (by change z.heights.val.length < _;omega),
      fun r i old => (update r i).mpr (.inl old)⟩,?_,rfl,⟨⟨nextMemo,profile.trans mode,
      limit.trans cap,clear⟩,v.atNode,v.below,?_,?_,stack,by omega,weigh,?_,?_,?_,?_⟩,?_⟩
    · rw [step _ go,resume,clear]
    · change z.heights.val.length < _
      omega
    · intro onPath
      obtain ⟨i,atP,_⟩ := memo.active p onPath
      exact seen ⟨i,atP⟩
    · exact (update _ _).mpr (.inr ⟨rfl,rfl⟩)
    · exact add.trans (congrArg (cost.prior.val + ·) weigh.symm)
    · rw [cap] at fits
      simpa [start,add] using fits
    · intro n upper
      simpa [start,weigh] using upper.first
    · simp [start]
    intro result tr
    have same : reached t = includePart (reached w) p := by
      funext y
      apply propext
      constructor
      · rintro ⟨j,h⟩
        rcases (update _ _).mp h with old|⟨eq,_⟩
        · exact .inl ⟨j,old⟩
        exact .inr eq
      rintro (⟨j,h⟩|eq)
      · exact ⟨j,(update _ _).mpr (.inl h)⟩
      exact ⟨_,(update _ _).mpr (.inr ⟨eq,rfl⟩)⟩
    refine Traversal.first seen original (by rwa [cap] at fits) ?_
    rw [←same]
    exact tr
  have bounded : z.limit.val < Usize.max := by rw [cap];exact c.bound
  have stop := excessive (path := cost) bounded memo.index seen charge (Nat.lt_of_not_ge fits)
  refine .inl (.inl ⟨.Depth z.limit s,step _ stop,?_,?_⟩)
  · rintro ⟨n,h,under⟩
    rw [cap] at fits
    exact fits (le_trans (Nat.add_le_add_left h.first _) under)
  rw [cap]
  exact Traversal.exceeds seen original (by rw [←cap]; omega)

end RustM4.Structural
