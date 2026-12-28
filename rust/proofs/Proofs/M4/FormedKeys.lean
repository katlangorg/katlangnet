import Proofs.M4.DomainOf
import Proofs.M4.FactMap

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {ks : List Key} {h : Table} {sys : signature.System} {d : Domain}

/-- A domain has exactly the guarded keys of a reference system when
the reference's link bits mark those keys. The full equation system
may also have unreferenced links or classified imports. -/
theorem key_order (formed : Formed sys ks d) (distinct : ks.Nodup)
    (keys : ids ks = h.model.keys) (links : h.keys = localLinks sys ks)
    (guarded : ∀ k ∈ ks, (h.model.equation k.val).isLink = (watching sys ks).contains k) :
    KeyOrder h d := by
  refine ⟨by rwa [formed.keys],links.trans formed.links.symm,?_,?_,?_⟩
  · rw [links,KatLang.SignatureCompletion.links,←keys,localLinks,ids,ids,List.filter_map]
    apply congrArg (List.map UScalar.val)
    apply List.filter_congr
    intro k mem
    exact (guarded k mem).symm
  · rw [formed.links]
    exact distinct.filter _
  intro k mem
  rw [formed.keys]
  rw [formed.links] at mem
  exact (List.mem_filter.mp mem).1

end RustM4.Support
