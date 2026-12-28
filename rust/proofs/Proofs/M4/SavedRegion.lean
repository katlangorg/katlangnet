import Proofs.M4.HostMemo

/-! A completed visit retains its region key. Only the earlier path
through a shared handle matters to this statement. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph Regions

def Saved (g : graph.Graph) (d : Network) (root q : Part) (path : Path)
    (slots : List admission.aliases.Level) (c : catalog.Catalog) : Prop :=
  Multiple d root q → ∃ k tail, Coded slots k tail ∧
    Cut g (fun n => External g d n q) path tail ∧ Visited c q k

variable {g : graph.Graph} {d : Network} {root q : Part} {path : Path}
    {xs ys : List admission.aliases.Level} {c t : catalog.Catalog}

theorem Saved.grow (saved : Saved g d root q path xs c)
    (levels : ∃ more, ys = xs ++ more) (kept : ∀ q r, Visited c q r → Visited t q r) :
    Saved g d root q path ys t := by
  intro shared
  obtain ⟨k,tail,read,cut,stored⟩ := saved shared
  exact ⟨k,tail,read.grow levels,cut,kept _ _ stored⟩

theorem Saved.outside {i : graph.Instance}
    (saved : Saved g d root (.Body i) (outside g i path) xs c) :
    Saved g d root (.Body i) path xs c := by
  by_cases reset : rooted g i = true
  · intro shared
    obtain ⟨k,tail,read,cut,stored⟩ := saved shared
    simp only [RustM4.HostRules.outside,reset,↓reduceIte] at cut
    cases cut
    refine ⟨k,[],read,Cut.no_reads _ _ ?_,stored⟩
    intro n need
    cases need with
    | direct relevant | childHead relevant => exact relevant reset
  simpa [RustM4.HostRules.outside,reset] using saved

theorem Lookup.saved {v : Validation} {fresh : Bool} {w : Meter}
    (h : Lookup g d root v q path fresh t w) (ok : w.failure = none) :
    Saved g d root q path v.chains.slots.val t := by
  intro shared
  obtain ⟨k,_,noted,used⟩ := h.answer ok
  obtain ⟨tail,code,cut⟩ := used shared
  exact ⟨k,tail,code,cut,(noted.saved q k).mpr (.inr ⟨.inl shared,rfl,rfl⟩)⟩

end RustM4.HostRules
