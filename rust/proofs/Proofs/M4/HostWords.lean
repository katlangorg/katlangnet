import Proofs.M4.HostBuilder
import Proofs.M4.Intern
import Relations.M4.Registration

/-! Every name table that the public builder can produce gives one handle to
one spelling. Only the name operation changes the table. -/

namespace RustM4.Host.Vocabulary

open Aeneas.Std katlang_kernel RustM2

variable {t u : graph.Names}

/-- A successful insertion keeps the index, at any size of the table. -/
theorem interned (h : Words.Indexed t) {text : Slice U16} {i : graph.Name}
    (run : graph.Names.intern t text = .ok (i,u)) : Words.Indexed u := by
  by_cases room : t.words.val.length < Usize.max
  · obtain ⟨j,v,run',done⟩ := Words.intern h room text
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans run'))
    exact done.index
  · rw [graph.Names.intern] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨key,_,run⟩ := returned run
    obtain ⟨⟨⟨id,fresh⟩,c⟩,add,run⟩ := returned run
    rw [catalog.Catalog.intern] at add
    obtain ⟨o,_,add⟩ := returned add
    cases o with
    | none =>
      obtain ⟨v,push,_⟩ := returned add
      have full : ¬t.index.keys.val.length < Usize.max := by rwa [h.size]
      rw [alloc.vec.Vec.push] at push
      split at push
      · next small =>
        have bound : U32.max ≤ Usize.max := by
          rcases Usize.bounds_eq with h|h
          · rw [h]
          · rw [h]
            simp [U32.max,U64.max,U32.numBits,U64.numBits]
        simp only [Bool.or_eq_true,decide_eq_true_eq] at small
        omega
      · simp at push
    | some j =>
      cases Result.ok_injective add
      cases Result.ok_injective run
      exact h

/-! Every other operation keeps the table. -/

theorem edited {g i a back} (h : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) :
    (back x).names = g.names := by
  rw [graph.Graph.edit] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨o,_⟩,_,h⟩ := returned h
  cases o with
  | none => simp at h
  | some =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl

theorem slot {g k v g'} (h : graph.Graph.slot g k = .ok (v,g')) : g'.names = g.names := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

theorem property {g p m g'} (h : graph.Graph.declare g p = .ok (m,g')) : g'.names = g.names := by
  rw [graph.Graph.declare] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,step,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact edited step _

theorem properties {it ds g a owner g' a'} (tail : Rest it ds)
    (h : host.declare_loop it g a owner = .ok (g',a')) : g'.names = g.names := by
  induction ds generalizing it g a with
  | nil =>
    rw [host.declare_loop,exhausted tail,bind_ok] at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | cons d ds ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.declare_loop,get,bind_ok] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,add,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    exact (ih rest h).trans (property add)

theorem declare {g a owner l g' a'} (h : host.declare g a owner l = .ok (g',a')) :
    g'.names = g.names := by
  rw [host.declare] at h
  obtain ⟨⟨_,_⟩,opens,h⟩ := returned h
  obtain ⟨⟨_,_⟩,parent,h⟩ := returned h
  simp only [core.slice.Slice.iter,bind_ok] at h
  exact (properties (rest_start _) h).trans ((edited parent _).trans (edited opens _))

theorem term {g e y g'} (h : host.term g e = .ok (y,g')) : g'.names = g.names := by
  cases e <;> simp only [host.term] at h
  all_goals try exact (congrArg graph.Graph.names (Prod.mk.inj (Result.ok_injective h)).2).symm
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

theorem signature {g ps id g'} (h : graph.Graph.signature g ps = .ok (id,g')) :
    g'.names = g.names := by
  rw [graph.Graph.signature] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

theorem branches {g g' owner it xs} (tail : Rest it xs)
    (h : host.Submission.algorithm_loop it g owner = .ok g') : g'.names = g.names := by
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

theorem made {s a i b} (h : host.Submission.algorithm s a = .ok (i,b)) :
    b.arena.names = s.arena.names := by
  rw [host.Submission.algorithm] at h
  obtain ⟨⟨body,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,add,h⟩ := returned h
  obtain ⟨⟨_,_⟩,e₁,h⟩ := returned h
  obtain ⟨⟨alg,k⟩,e₂,h⟩ := returned h
  have prior := (edited e₂ {alg with written := a.identity}).trans
    ((edited e₁ _).trans (slot add))
  cases body <;> dsimp only at h
  case User =>
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₄,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (declare decl).trans ((edited e₄ _).trans ((edited e₃ _).trans prior))
  case Alias =>
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (declare decl).trans ((edited e₃ _).trans prior)
  case Conditional =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨g,_⟩,same,h⟩ := returned h
    have old : g.names = s.arena.names := by
      split at same <;> obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective same) <;> exact prior
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    simp only [core.slice.Slice.iter,bind_ok] at h
    obtain ⟨_,arms,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (declare decl).trans ((branches (rest_start _) arms).trans ((edited e₃ _).trans old))

theorem level {s l names i t} (h : host.Submission.level_with_parameters s l names = .ok (i,t)) :
    t.arena.names = s.arena.names := by
  rw [host.Submission.level_with_parameters] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,sig,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact signature sig

theorem built {s levels} (made' : Built s levels) : Words.Indexed s.arena.names := by
  induction made' with
  | start h =>
    rw [host.submission,graph.Graph.empty] at h
    obtain ⟨g,empty,h⟩ := returned h
    obtain ⟨n,fresh,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    cases Result.ok_injective empty
    cases Result.ok_injective h
    have same : n = ⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩ :=
      Result.ok_injective (fresh.symm.trans (by simp [graph.Names.new,catalog.Catalog.new,RustM3.Names.blank]))
    rw [same]
    exact .empty
  | «name» _ h prior =>
    rw [host.Submission.name] at h
    obtain ⟨⟨_,_⟩,add,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact interned prior add
  | expr _ h prior =>
    rw [host.Submission.expression] at h
    obtain ⟨⟨_,_⟩,read,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    rw [graph.Graph.expression] at put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective put)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [←term read] at prior
    exact prior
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
    rw [←signature sig] at prior
    exact prior
  | level _ h prior =>
    rw [host.Submission.level] at h
    obtain ⟨_,_,h⟩ := returned h
    rwa [level h]
  | named _ h prior => rwa [level h]
  | builtin _ h prior =>
    unfold host.Submission.builtin at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,add,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₁,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₂,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [←slot add,←edited e₁,←edited e₂] at prior
    exact prior
  | algorithm _ h prior => rwa [made h]

/-- The registration of the supplied levels keeps the names. -/
theorem packed {g a ps t b} (h : Registration.Packed g a ps t b) : t.names = g.names := by
  induction h with
  | nil => rfl
  | more add _ ih =>
    rw [ih,add.frame]

end RustM4.Host.Vocabulary
