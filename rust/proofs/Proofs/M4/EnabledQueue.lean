import Proofs.M4.Configured
import Relations.M4.DeferredOffer

/-! Initial loading after the source length checks. Distinguish an
absent root from a scan that actually returns no eager sites. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

private theorem quiet_end {x y : State} {flag xs}
    (start : NoImports x flag) (quiet : Quiet x y xs) (waiting : Deferred xs = true) :
    NoImports y flag := by
  obtain ⟨r,s,p,c,e,b,_,_,m⟩ := quiet
  obtain ⟨⟨requests,sources,splices,blocked,cancelled⟩,enabled,missing⟩ := start
  exact ⟨⟨by rw [r,requests],by rw [s,sources],by rw [p,splices],
    b.trans blocked,c.trans cancelled⟩,e.trans enabled,by simp [m,missing,waiting]⟩

theorem enabled_queue {g root prelude settings table notes state g' notes'}
    (h : modules.acquire.load g root prelude settings (some table) notes =
      .ok (state,g',notes')) :
    ∃ l arena, modules.acquire.Loader.new g settings table = .ok (l,arena) ∧
      (root = none ∧
          NoImports state settings.blocked ∨
        ∃ id xs, root = some id ∧
          modules.discover.sites arena l.directive ⟨id,false,1#usize⟩ = .ok xs ∧
          (Deferred xs.val = true → NoImports state settings.blocked)) := by
  unfold modules.acquire.load at h
  obtain ⟨⟨l,arena⟩,new,h⟩ := returned h
  obtain ⟨cold,empty,before,enabled,clean⟩ := initial new
  have start : NoImports l.state settings.blocked := ⟨before,enabled,clean⟩
  refine ⟨l,arena,new,?_⟩
  cases root with
  | none =>
    cases Result.ok_injective h
    exact .inl ⟨rfl,start⟩
  | some id =>
    obtain ⟨v,disc,h⟩ := returned h
    obtain ⟨⟨u,_,_⟩,run,h⟩ := returned h
    cases Result.ok_injective h
    obtain ⟨xs,get,stack,same⟩ := discovered empty disc
    have prior : NoImports v.state settings.blocked := by rw [same]; exact start
    have frozen : Cold v := by rw [same]; exact cold
    exact .inr ⟨id,xs,rfl,get,fun waiting =>
      quiet_end prior (execute frozen prior.1.2.2.2.2 stack (.inr waiting) run) waiting⟩

end RustM4.Loading
