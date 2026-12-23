import Proofs.Invocation

/-! Frame facts for supply formation, plain binding and the later VALUE reads. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

/-- Exactly the VALUE completions projected in the public trace. -/
def finished (c : NeedCell) : Option Expr :=
  match c.suspension, c.state with
  | .expression e _ _, .completed _ => some e
  | _, _ => none

theorem completed_view (s : EvalState) :
    completed s = s.needs.toList.filterMap finished := by rfl

/-- Only new cells with no completed ordinary expression. This permits
fresh activations, plan callee cells and changes to property publication. -/
def Extends (s t : EvalState) : Prop :=
  ∃ fresh, t.needs.toList = s.needs.toList ++ fresh ∧ fresh.filterMap finished = []

structure Silent (s t : EvalState) : Prop where
  heap : Extends s t
  aliases : t.aliasCells = s.aliasCells
  tick : t.tickCounter = s.tickCounter
  cache : t.zeroArgPropertyCache = s.zeroArgPropertyCache
  active : t.activeZeroArgProperties = s.activeZeroArgProperties

variable {s t u : EvalState} {i : Nat} {c : NeedCell}

theorem Extends.refl (s : EvalState) : Extends s s := ⟨[],by simp,rfl⟩

theorem Extends.trans (h : Extends s t) (k : Extends t u) : Extends s u := by
  obtain ⟨a,ha,fa⟩ := h
  obtain ⟨b,hb,fb⟩ := k
  exact ⟨a++b,by simp [hb,ha],by simp [fa,fb]⟩

theorem Extends.completions (h : Extends s t) : completed t = completed s := by
  obtain ⟨xs,he,eq⟩ := h
  simp [completed_view,he,eq]

theorem Extends.get (h : Extends s t) (cell : s.needs[i]? = some c) :
    t.needs[i]? = some c := by
  obtain ⟨xs,he,_⟩ := h
  have lt : i < s.needs.size := Array.getElem?_eq_some_iff.mp cell |>.choose
  rw [← Array.getElem?_toList,he,List.getElem?_append_left (by simpa using lt)]
  simpa using cell

theorem Extends.size (h : Extends s t) : s.needs.size ≤ t.needs.size := by
  obtain ⟨xs,he,_⟩ := h
  rw [← Array.length_toList,← Array.length_toList (xs := t.needs),he]
  simp

theorem Silent.refl (s : EvalState) : Silent s s := ⟨.refl _,rfl,rfl,rfl,rfl⟩

theorem Silent.trans (h : Silent s t) (k : Silent t u) : Silent s u :=
  ⟨h.heap.trans k.heap,k.aliases.trans h.aliases,k.tick.trans h.tick,
    k.cache.trans h.cache,k.active.trans h.active⟩

def allocate (s : EvalState) (x : NeedSuspension) : EvalState :=
  { s with needs := s.needs.push { suspension := x } }

theorem allocation (s : EvalState) (x : NeedSuspension) :
    (allocateNeed x).runState s = (.ok s.needs.size,allocate s x) := rfl

theorem allocate_get (s : EvalState) (x : NeedSuspension) :
    (allocate s x).needs[s.needs.size]? = some { suspension := x } := by simp [allocate]

theorem silent_alloc (s : EvalState) (x : NeedSuspension) : Silent s (allocate s x) := by
  refine ⟨⟨[{ suspension := x }],by simp [allocate],?_⟩,rfl,rfl,rfl,rfl⟩
  cases x <;> rfl

end Execution
end RustM2
