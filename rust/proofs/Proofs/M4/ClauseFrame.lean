import Proofs.M4.Route
import Proofs.M4.ClauseRequest
import Relations.M4.Completion

/-! Selection uses a fresh report sink, updated program and resumed
scopes. The written document and the address of the *original* pending
clause survive those changes. No intermediate pass supplies admission. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def Origin (d : raw.Document) (body : graph.Instance) (a : Analysis) : Prop :=
  a.document = d ∧ a.clause = some body ∧ a.admission = none

variable {d : raw.Document} {body : graph.Instance} {a b : Analysis}

theorem started {r} (start : materialization.begin a r = .ok b) :
    Origin a.document r.item.body b := by
  rw [materialization.begin] at start
  iterate 5 obtain ⟨_,_,start⟩ := returned start
  split at start
  · cases Result.ok_injective start
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  exact ⟨rfl,rfl,rfl⟩

theorem copied {item next} (orig : Origin d body a)
    (copy : materialization.copied a item = .ok (next,b)) : Origin d body b := by
  rw [materialization.copied] at copy
  obtain ⟨_,_,copy⟩ := returned copy
  obtain ⟨⟨_,_⟩,_,copy⟩ := returned copy
  obtain ⟨_,_,copy⟩ := returned copy
  obtain ⟨_,_,copy⟩ := returned copy
  obtain ⟨_,_,copy⟩ := returned copy
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective copy)
  exact orig

theorem loaded {r item table} (orig : Origin d body a)
    (load : materialization.load a r item table = .ok b) : Origin d body b := by
  rw [materialization.load] at load
  obtain ⟨⟨_,_,_⟩,_,load⟩ := returned load
  simp only [uncurry_apply_pair] at load
  split at load
  · obtain ⟨_,_,load⟩ := returned load
    cases Result.ok_injective load
    exact orig
  obtain ⟨o,_,load⟩ := returned load
  cases o with
  | none => cases Result.ok_injective load; exact orig
  | some =>
    obtain ⟨_,_,load⟩ := returned load
    cases Result.ok_injective load
    exact orig

private theorem exposed {item family} (orig : Origin d body a)
    (run : materialization.expose a item family = .ok b) : Origin d body b := by
  rw [materialization.expose] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨ok,_,run⟩ := returned run
  cases ok with
  | false =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact orig
  | true =>
    simp only [↓reduceIte] at run
    split at run
    · obtain ⟨doc,site,fresh⟩ := Route.checks_context run
      exact ⟨doc.trans orig.1,site.trans orig.2.1,fresh.trans orig.2.2⟩
    cases Result.ok_injective run
    exact orig

theorem compiled {item place} (orig : Origin d body a)
    (run : materialization.compile a item place = .ok b) : Origin d body b := by
  rw [materialization.compile] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨doc,site,fresh⟩ := Route.limits_context run
    exact ⟨doc.trans orig.1,site.trans orig.2.1,fresh.trans orig.2.2⟩
  iterate 5 obtain ⟨_,_,run⟩ := returned run
  obtain ⟨s,resolved,run⟩ := returned run
  obtain ⟨doc,_,_,_,_,fresh,_⟩ := Route.resolution_frame resolved
  have kept : Origin d body s :=
    ⟨doc.trans orig.1,(Route.resolution_clause resolved).trans orig.2.1,fresh.trans orig.2.2⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨c,expose,run⟩ := returned run
  have current : Origin d body c := by
    dsimp only [uncurry_apply_pair] at expose
    split_ifs at expose <;> first
      | refine exposed ?_ expose; exact kept
      | cases Result.ok_injective expose; exact kept
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨doc,site,fresh⟩ := Route.limits_context run
  exact ⟨doc.trans current.1,site.trans current.2.1,fresh.trans current.2.2⟩

end RustM4.Clauses
