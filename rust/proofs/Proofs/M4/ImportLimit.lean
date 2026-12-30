import Proofs.M4.ImportRelay
import Proofs.M4.Weights

/-! The per-source length refusal precedes the aggregate charge. The
charge uses saturating addition and does not update the aggregate on
refusal, for a cache hit as well as a fresh response. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

def missing (l : Loader) := {l with state := {l.state with missing := true}}

def charged (l : Loader) (len : Usize) :=
  {l with state := {l.state with aggregate := core.num.Usize.saturating_add l.state.aggregate len}}

theorem refusal (l : Loader) (n : reports.Reports) (site : Option graph.Site)
    (why : modules.source.Issue) :
    ∃ out, Loader.refuse l n site why = .ok (missing l,out) ∧
      reports.Reports.record n .Loading site (.Loading why) .Error = .ok out := by
  obtain ⟨out,run⟩ := Configured.report n .Loading site (.Loading why) .Error
  exact ⟨out,by rw [Loader.refuse,reports.Reports.error,run,bind_ok];rfl,run⟩

theorem charge (l : Loader) (n : reports.Reports) (r : Request) (len : Usize) (cached : Bool)
    (bounded : l.limits.aggregate.val < Usize.max) :
    if l.state.aggregate.val + len.val ≤ l.limits.aggregate.val then
      cache.Loader.charge l n r len cached = .ok (true,charged l len,n) ∧
      (charged l len).state.aggregate.val = l.state.aggregate.val + len.val
    else
      ∃ out, cache.Loader.charge l n r len cached = .ok (false,missing l,out) ∧
        reports.Reports.record n .Loading r.site (.Loading (.Aggregate r.target.url len
          (core.num.Usize.saturating_add l.state.aggregate len) l.limits.aggregate cached))
          .Error = .ok out := by
  let sum := core.num.Usize.saturating_add l.state.aggregate len
  have cmp : sum > l.limits.aggregate ↔ ¬l.state.aggregate.val + len.val ≤ l.limits.aggregate.val := by
    change l.limits.aggregate < sum ↔ _
    rw [UScalar.lt_equiv]
    unfold sum
    rw [Structural.saturated]
    omega
  split
  · rename_i fits
    have low : ¬ sum > l.limits.aggregate := fun h => cmp.mp h fits
    unfold sum at low
    refine ⟨?_,?_⟩
    · simp only [cache.Loader.charge,lift,bind_ok,ite_eq_right low,charged]
    · change sum.val = _
      rw [Structural.saturated]
      omega
  rename_i high
  obtain ⟨out,step,record⟩ := refusal l n r.site
    (.Aggregate r.target.url len sum l.limits.aggregate cached)
  have excess := cmp.mpr high
  unfold sum at step excess
  exact ⟨out,by simp only [cache.Loader.charge,lift,bind_ok,ite_eq_left excess,
    step,uncurry_apply_pair],record⟩

theorem too_long {text : Slice U16} (l : Loader) (g : graph.Graph) (n : reports.Reports)
    (r : Request) (room : Room) (over : text.val.length > 2097152) :
    ∃ out, Loader.accept l g n r room text = .ok (missing l,g,out) ∧
      reports.Reports.record n .Loading r.site
        (.Loading (.Length r.target.url (Slice.len text))) .Error = .ok out := by
  obtain ⟨out,step,record⟩ := refusal l n r.site (.Length r.target.url (Slice.len text))
  have high : Slice.len text > lexer.MAX_SOURCE := by simpa [lexer.MAX_SOURCE] using over
  exact ⟨out,by simp only [Loader.accept,ite_eq_left high,step,bind_ok,uncurry_apply_pair],record⟩

end RustM4.SourceImage.Imported
