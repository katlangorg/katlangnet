import Proofs.M4.HostOwned

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

private theorem term {g e y g'} (h : host.term g e = .ok (y,g')) :
    Owned g → Owned g' := by
  cases e <;> simp only [host.term] at h
  all_goals try (obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact id)
  case Binary =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact id
  case Compare =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact id

theorem level {s l names i t}
    (h : host.Submission.level_with_parameters s l names = .ok (i,t))
    (prior : Owned s.arena) : Owned t.arena := by
  rw [host.Submission.level_with_parameters] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,sig,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact signature sig prior

theorem private_tables {s levels} (built : Built s levels) : Owned s.arena := by
  induction built with
  | start h =>
    rw [host.submission,graph.Graph.empty] at h
    obtain ⟨g,empty,h⟩ := returned h
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,first,empty⟩ := returned empty
    cases Result.ok_injective empty
    cases Result.ok_injective h
    simp [Owned,pushedAny first]
  | «name» _ h prior =>
    rw [host.Submission.name] at h
    obtain ⟨⟨_,_⟩,_,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact prior
  | expr _ h prior =>
    rw [host.Submission.expression] at h
    obtain ⟨⟨_,_⟩,read,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    rw [graph.Graph.expression] at put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective put)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have ok := term read prior
    exact ok
  | rows _ h prior =>
    rw [host.Submission.rows] at h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    rw [graph.Graph.bundle] at put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective put)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact prior
  | patterns _ h prior =>
    rw [host.Submission.patterns] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,sig,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact signature sig prior
  | level _ h prior =>
    rw [host.Submission.level] at h
    obtain ⟨_,_,h⟩ := returned h
    exact level h prior
  | named _ h prior => exact level h prior
  | builtin _ h prior =>
    unfold host.Submission.builtin at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,slot,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨i,_,h⟩ := returned h
    obtain ⟨⟨x,_⟩,e₁,h⟩ := returned h
    obtain ⟨⟨y,_⟩,e₂,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have one := edited_body e₁ {x with identity := i} (append_body prior slot) id
    exact edited_body e₂ {y with written := i} one id
  | algorithm _ h prior => exact made h prior

theorem stored {s levels} (built : Built s levels) : Stored s.arena := by
  obtain ⟨first,good⟩ := private_tables built
  have noLevels : s.arena.levels.val = [] := built.valid.1
  exact ⟨first,fun a h => (good a h).2,fun a h => (good a h).1,by simp [noLevels]⟩

end RustM4.Host.Storage
