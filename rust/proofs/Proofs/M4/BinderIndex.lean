import Proofs.M4.Declarations
import Proofs.M4.Patterns

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {id : graph.Patterns}
variable {c : walk.PatternWalk} {ps : List graph.Pattern}

theorem one_binder (aligned : Aligned s.captures) (id : graph.Patterns) (p : graph.Pattern)
    (room : s.captures.entries.val.length < Usize.max) :
    ∃ t, scope.Scopes.register_pattern s id p = .ok {s with captures := t} ∧ Aligned t ∧
      t.entries.val.length ≤ s.captures.entries.val.length + 1 ∧
      Extends s.captures t id ([p].filterMap named) := by
  cases h : p.kind with
  | Bind b =>
    obtain ⟨_,u,run,ok,len,added⟩ :=
      inserted aligned id b.name ⟨b,p.written,p.origin⟩ room
    exact ⟨u,by simp [scope.Scopes.register_pattern,h,run],ok,len,
      by simpa [named,h] using added⟩
  | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
    exact ⟨s.captures,by simp [scope.Scopes.register_pattern,h],aligned,by omega,
      by simpa [named,h] using Extends.refl s.captures id⟩

theorem register_all (aligned : Aligned s.captures) (id : graph.Patterns)
    (ready : Patterns.Ready g c ps)
    (room : s.captures.entries.val.length + ps.length ≤ Usize.max) :
    ∃ t, scope.Scopes.register_signature_loop g s id c = .ok {s with captures := t} ∧
      Aligned t ∧ t.entries.val.length ≤ s.captures.entries.val.length + ps.length ∧
      Extends s.captures t id (ps.filterMap named) := by
  induction ps generalizing s c with
  | nil =>
    obtain ⟨_,endAt,_⟩ := Patterns.advance ready
    exact ⟨s.captures,by rw [scope.Scopes.register_signature_loop,endAt];simp,
      aligned,by simp,.refl _ _⟩
  | cons p ps ih =>
    obtain ⟨d,get,tail⟩ := Patterns.advance ready
    simp only [List.length_cons] at room
    obtain ⟨t,run,ok,size,one⟩ := one_binder aligned id p (by omega)
    obtain ⟨u,done,valid,len,added⟩ :=
      ih (s := {s with captures := t}) ok tail (by simp;omega)
    simp only at len
    refine ⟨u,?_,valid,by simp;omega,?_⟩
    · rw [scope.Scopes.register_signature_loop,get,bind_ok]
      simp [run]
      exact done
    have result := one.append added
    rwa [←List.filterMap_append,List.singleton_append] at result

theorem register_signature (aligned : Aligned s.captures)
    (expanded : NamesAt g id ps)
    (room : s.captures.entries.val.length + ps.length ≤ Usize.max) :
    ∃ t, scope.Scopes.register_signature s g id = .ok {s with captures := t} ∧
      Aligned t ∧ t.entries.val.length ≤ s.captures.entries.val.length + ps.length ∧
      Extends s.captures t id (ps.filterMap named) := by
  obtain ⟨_,read,tree⟩ := expanded
  obtain ⟨_,start,ready⟩ := Patterns.start read tree
  obtain ⟨t,run,ok,len,all⟩ := register_all aligned id ready room
  exact ⟨t,by simp [scope.Scopes.register_signature,start,run],ok,len,all⟩

end RustM4.Ownership
