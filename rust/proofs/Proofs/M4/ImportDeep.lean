import Proofs.M4.ImportRun
import Proofs.M4.ImportLimit

/-! If the parsed child is too tall for the call site, the loader
relays its diagnostics, refuses the request and leaves the original
source, graph and work stack in place. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 modules.acquire

theorem too_deep {l : Loader} {s : modules.source.Source} {u room}
    (atUnit : Recorded l.state u s) (excess : ¬within s room)
    (g : graph.Graph) (n : reports.Reports) (r : Request) :
    ∃ middle out, Relayed r u s.tree.diagnostics n middle ∧
      Loader.parsed l g n r u room = .ok (missing l,g,out) ∧
      reports.Reports.record middle .Loading r.site (.Loading (.Nested r.target.url)) .Error =
        .ok out := by
  obtain ⟨mid,notes⟩ := warnings r u s.tree.diagnostics n
  obtain ⟨out,refused,logged⟩ := refusal l mid r.site (.Nested r.target.url)
  refine ⟨mid,out,notes,?_,logged⟩
  obtain ⟨height,ht,over⟩ : ∃ height, s.tree.height = some height ∧ height > room := by
    cases get : s.tree.height with
    | none => exact (excess (by simp [within,get])).elim
    | some level =>
      refine ⟨level,rfl,?_⟩
      exact of_not_not fun no => excess (by simpa [within,get] using no)
  obtain ⟨a,step,tail⟩ := notes
  unfold Lowering.enumerated at step
  cases drop : s.tree.diagnostics.dropped <;> simp only [Dropped,drop] at tail
  · subst mid
    simp only [Loader.parsed,lookup atUnit,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,uncurry_apply_pair,
      step,drop,ht,ite_eq_left over,refused]
  simp only [Loader.parsed,lookup atUnit,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,uncurry_apply_pair,
    step,drop,tail,ht,ite_eq_left over,refused]

end RustM4.SourceImage.Imported
