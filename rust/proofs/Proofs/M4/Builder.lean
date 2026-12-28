import Proofs.M4.Host
import Proofs.M4.Incoming
import Relations.M4.Builder

/-! Characterization of the private storage of a public submission. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2

private theorem term {g e y g'} (h : host.term g e = .ok (y,g')) :
    header g' = header g := by
  cases e <;> simp only [host.term] at h
  all_goals try exact (congrArg header (Prod.mk.inj (Result.ok_injective h)).2).symm
  case Binary =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  case Compare =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl

private theorem signature {g ps id g'} (h : graph.Graph.signature g ps = .ok (id,g')) :
    header g' = header g := by
  rw [graph.Graph.signature] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

private theorem branches {g g' owner it xs} (tail : Rest it xs)
    (h : host.Submission.algorithm_loop it g owner = .ok g') :
    header g' = header g := by
  induction xs generalizing it g with
  | nil =>
    rw [host.Submission.algorithm_loop,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    rfl
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.Submission.algorithm_loop,get,bind_ok] at h
    obtain ⟨⟨_,_⟩,edit,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    exact (ih rest h).trans (edited edit _)

private theorem made {s a i b} (h : host.Submission.algorithm s a = .ok (i,b)) :
    header b.arena = header s.arena ∧ b.parents = s.parents := by
  rw [host.Submission.algorithm] at h
  obtain ⟨⟨body,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,slot,h⟩ := returned h
  obtain ⟨⟨_,_⟩,e₁,h⟩ := returned h
  obtain ⟨⟨alg,k⟩,e₂,h⟩ := returned h
  have prior := (edited e₂ {alg with written := a.identity}).trans
    ((edited e₁ _).trans (reserve slot))
  cases body <;> dsimp only at h
  case User =>
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₄,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨(declare decl).trans ((edited e₄ _).trans ((edited e₃ _).trans prior)),rfl⟩
  case Alias =>
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨(declare decl).trans ((edited e₃ _).trans prior),rfl⟩
  case Conditional =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨g,_⟩,same,h⟩ := returned h
    have old : header g = header s.arena := by
      split at same <;> obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective same) <;> exact prior
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    simp only [core.slice.Slice.iter,bind_ok] at h
    obtain ⟨_,arms,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨(declare decl).trans
      ((branches (rest_start _) arms).trans ((edited e₃ _).trans old)),rfl⟩

private theorem allocated {s level names i s'}
    (h : host.Submission.level_with_parameters s level names = .ok (i,s')) :
    header s'.arena = header s.arena ∧ i.val = s.parents.val.length ∧
    ∃ ps, s'.parents.val = s.parents.val ++ [(level,ps)] := by
  rw [host.Submission.level_with_parameters] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨ps,g⟩,sig,h⟩ := returned h
  obtain ⟨_,push,h⟩ := returned h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨signature sig,rfl,ps,?_⟩
  rw [alloc.vec.Vec.push] at push
  split at push
  · cases Result.ok_injective push
    simp
  simp at push

theorem pushedAny {α : Type} {v u : Vec α} {x : α}
    (add : alloc.vec.Vec.push v x = .ok u) : u.val = v.val ++ [x] := by
  rw [alloc.vec.Vec.push] at add
  split at add
  · cases Result.ok_injective add
    simp
  simp at add

def Initial (s : host.Submission) : Prop :=
  header s.arena = (alloc.vec.Vec.new _,some [])

private theorem parent {s level names id s' levels}
    (prior : Initial s ∧ s.parents.val.map Prod.fst = levels)
    (h : host.Submission.level_with_parameters s level names = .ok (id,s')) :
    Initial s' ∧ s'.parents.val.map Prod.fst = levels ++ [level] := by
  obtain ⟨same,_,_,put⟩ := allocated h
  exact ⟨by rw [Initial,same];exact prior.1,by simp [put,prior.2]⟩

theorem Built.ready {s levels} (built : Built s levels) :
    Initial s ∧ s.parents.val.map Prod.fst = levels := by
  induction built with
  | start h =>
    rw [host.submission,graph.Graph.empty] at h
    obtain ⟨g,empty,h⟩ := returned h
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,first,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    cases Result.ok_injective empty
    cases Result.ok_injective h
    refine ⟨?_,rfl⟩
    simp [Initial,header,pushedAny first]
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
    exact ⟨(term read).trans prior.1,prior.2⟩
  | rows _ h prior =>
    rw [host.Submission.rows] at h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    rw [graph.Graph.bundle] at put
    obtain ⟨_,push,put⟩ := returned put
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective put)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_,prior.2⟩
    have old := prior.1
    simp only [Initial,header] at old ⊢
    rw [pushedAny push]
    exact (by
      have read := (Prod.mk.inj old).2
      obtain ⟨_,seen,_⟩ := Option.map_eq_some_iff.mp read
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp seen).choose]
      exact old)
  | patterns _ h prior =>
    rw [host.Submission.patterns] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,sig,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨(signature sig).trans prior.1,prior.2⟩
  | level _ h prior =>
    rw [host.Submission.level] at h
    obtain ⟨_,_,h⟩ := returned h
    exact parent prior h
  | named _ h prior => exact parent prior h
  | builtin _ h prior =>
    unfold host.Submission.builtin at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,slot,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₁,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₂,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_,prior.2⟩
    exact ((edited e₂ _).trans ((edited e₁ _).trans (reserve slot))).trans prior.1
  | algorithm _ h prior =>
    obtain ⟨same,ps⟩ := made h
    exact ⟨by rw [Initial,same];exact prior.1,by rw [ps,prior.2]⟩

theorem Built.valid {s levels} (built : Built s levels) :
    Registered s ∧ s.parents.val.map Prod.fst = levels := by
  obtain ⟨init,history⟩ := built.ready
  have same : s.arena.levels = alloc.vec.Vec.new _ := congrArg Prod.fst init
  exact ⟨by simp [Registered,same],history⟩

theorem registration {s levels} (built : Built s levels) {l names id b}
    (add : host.Submission.level_with_parameters s l names = .ok (id,b)) :
    id.val = levels.length ∧ Built b (levels ++ [l]) := by
  have len := congrArg List.length built.valid.2
  exact ⟨(allocated add).2.1.trans (by simpa using len),.named built add⟩

theorem public_mapping {s levels} (built : Built s levels) {e out}
    (h : host.submit s e = .ok out) :
    out.program.levels.val.length = levels.length ∧
    (∀ p, ¬ Misplaced out.program p) ∧
    (∀ p q : graph.Parent, p.val < levels.length → q.val < levels.length →
      (host.Decision.parent_token out p = host.Decision.parent_token out q ↔ p = q)) ∧
    (∀ p : graph.Parent, host.Decision.parent_token out p =
      .ok (if p.val < levels.length then some p else none)) := by
  obtain ⟨fresh,same⟩ := built.valid
  obtain ⟨⟨len,held⟩,_⟩ := submitted fresh h
  have eq : levels.length = s.parents.val.length := by rw [←same,List.length_map]
  rw [eq]
  exact ⟨len,no_misplaced held,fun _ _ l r => (handle_iff fresh h l r).1,
    returned_token fresh h⟩

end RustM4.Host
