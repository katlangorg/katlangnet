import Proofs.M4.ImportMove
import Proofs.M4.ImportLimit
import Proofs.M4.Priority

/-! A direct request uses its own source location or its holder's.
A nested request inherits the site saved by the parent. Failed
length and aggregate checks save no file. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

def heldAt (g : graph.Graph) (r : Request) : Prop :=
  ∀ i, r.literal.holder = some i → i.val < g.members.val.length

theorem origin (l : Loader) {g r} (valid : heldAt g r) :
    ∃ site, Loader.origin l g r = .ok site := by
  let owner := r.context.owner
  have source : ∃ o, modules.source.Modules.source l.state owner = .ok o := by
    by_cases zero : owner = 0#usize
    · exact ⟨none,by simp [modules.source.Modules.source,zero]⟩
    exact ⟨_,by simp [modules.source.Modules.source,zero,lift,fetch];rfl⟩
  obtain ⟨o,seen⟩ := source
  unfold owner at seen
  rw [Loader.origin,seen,bind_ok]
  cases o with
  | some _ => exact ⟨_,rfl⟩
  | none =>
    cases get : r.literal.holder with
    | none => exact ⟨_,rfl⟩
    | some i =>
      have hit := (Admit.property_iff g i _).mpr (List.getElem?_eq_getElem (valid i get))
      exact ⟨_,by simp only [hit,bind_ok];rfl⟩

theorem Files.missing {rs cap profile base l g units}
    (old : Files rs cap profile base (Loader.state l) g units) :
    Files rs cap profile base (Imported.missing l).state g units :=
  old.move rfl (.refl _) rfl fun _ hit => hit

theorem too_much {l : Loader} {text : Slice U16} (g : graph.Graph) (n : reports.Reports)
    (r : Request) (room : Room) (len : text.val.length ≤ 2097152)
    (limit : l.limits.aggregate.val < Usize.max)
    (over : ¬ l.state.aggregate.val + text.val.length ≤ l.limits.aggregate.val) :
    ∃ out, Loader.accept l g n r room text = .ok (missing l,g,out) ∧
      reports.Reports.record n .Loading r.site (.Loading (.Aggregate r.target.url
        (Slice.len text) (core.num.Usize.saturating_add l.state.aggregate (Slice.len text))
        l.limits.aggregate false)) .Error = .ok out := by
  have attempt := charge l n r (Slice.len text) false limit
  have short : ¬ Slice.len text > lexer.MAX_SOURCE := by simpa [lexer.MAX_SOURCE] using len
  rw [ite_eq_right (show ¬ l.state.aggregate.val + (Slice.len text).val ≤
    l.limits.aggregate.val from over)] at attempt
  obtain ⟨out,run,record⟩ := attempt
  exact ⟨out,by simp only [Loader.accept,ite_eq_right short,run,bind_ok,uncurry_apply_pair,
    Bool.false_eq_true,↓reduceIte],record⟩

end RustM4.SourceImage.Imported
