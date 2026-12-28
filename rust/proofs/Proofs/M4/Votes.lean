import Relations.M4.Votes
import Proofs.Unicode

namespace RustM4.Votes

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {d : Decoding} {s : Rule} {rows : List Row}

theorem fresh (d : Decoding) :
    ∃ r, signature.search.Rule.new = .ok r ∧ Count d r [] := by
  refine ⟨⟨0#usize,false,false,false,_⟩,rfl,⟨rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  intro f absent
  cases absent

theorem refuted (ok : Count d s rows) : Count d s (rows ++ [.refuted]) := by
  obtain ⟨a,b,c,e,f,g⟩ := ok
  constructor <;> simp [Row.isExhausted,Row.isGrounded,Row.isUndetermined,
    Row.isUngrounded,Row.isMeaningless,a,b,c,e,f]
  exact g

theorem no_fact (ok : Count d s rows) :
    Count d {s with meaningless := true} (rows ++ [.meaningless]) := by
  obtain ⟨a,b,c,e,_,g⟩ := ok
  constructor <;> simp [Row.isExhausted,Row.isGrounded,Row.isUndetermined,
    Row.isUngrounded,Row.isMeaningless,a,b,c,e]
  exact g

theorem record (ok : Count d s rows) (less : s.grounded.val < 2)
    {v : Vector} {f : Facts} (matched : d v f) (g : Ground) :
    ∃ t, signature.search.Rule.record s g v = .ok t ∧
      Count d t (rows ++ [.consistent (ground g) f]) := by
  obtain ⟨a,b,c,e,l,h⟩ := ok
  cases g with
  | Grounded =>
    have bound := RustM3.spaceForSource
    have size := RustM3.add_val s.grounded 1#usize (by simp; omega)
    refine ⟨{s with grounded := core.num.Usize.saturating_add s.grounded 1#usize, chosen := v},by simp [signature.search.Rule.record,lift],?_⟩
    have singleton : [.consistent .grounded f].filter Row.isGrounded = [.consistent .grounded f] := rfl
    constructor
    · simp [ground,a,Row.isExhausted]
    · simp [size,ground,b,singleton]
    · simp [ground,c,Row.isUndetermined]
    · simp [ground,e,Row.isUngrounded]
    · simp [ground,l,Row.isMeaningless]
    intro target unique
    simp only [ground,List.filter_append,singleton] at unique
    have len := congrArg List.length unique
    have empty : rows.filter Row.isGrounded = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append,List.length_singleton] at len
      omega
    simp [empty] at unique
    subst target
    exact matched
  | Unsupported =>
    refine ⟨{s with unsupported := true},rfl,?_⟩
    constructor <;> simp [ground,Row.isExhausted,Row.isGrounded,Row.isUndetermined,
      Row.isUngrounded,Row.isMeaningless,a,b,c,l]
    exact h
  | Undetermined =>
    refine ⟨{s with undetermined := true},rfl,?_⟩
    constructor <;> simp [ground,Row.isExhausted,Row.isGrounded,Row.isUndetermined,
      Row.isUngrounded,Row.isMeaningless,a,b,e,l]
    exact h

theorem cutoff (ok : Count d s rows) (enough : 2 ≤ s.grounded.val)
    (tail : List Row) (complete : tail.any Row.isExhausted = false) :
    Covered d s (rows ++ tail) := by
  refine .inr ⟨enough,by simp [ok.complete,complete],?_⟩
  simp only [List.filter_append,List.length_append]
  exact enough.trans (ok.grounded ▸ Nat.le_add_right _ _)

end RustM4.Votes
