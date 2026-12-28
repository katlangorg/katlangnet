import Relations.M4.FirstRefusal
import Proofs.M4.Architecture

/-! No two traversals of a given layout can disagree on the error,
its payload or the occurrence that supplies its location. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {q : Profile} {d : Diagram} {cap : Usize} {known : Reached}
  {path : List Part} {p : Part} {n : Nat} {s t : Place}

theorem Charge.place (a : Charge g q s p n t) {m u} (b : Charge g q s p m u) : t = u := by
  cases a <;> cases b <;> try rfl
  rename_i i e read f get
  cases Option.some.inj (read.symm.trans get)
  rfl

theorem Probe.unique {x y} (a : Probe d cap known path p n s x)
    (b : Probe d cap known path p n s y) : x = y := by
  cases a <;> cases b <;> try first | rfl | contradiction
  rename_i h _ _ left k _ _ right
  rw [left.unique right]

theorem FirstFault.unique {xs x y} (a : FirstFault g q d cap known path p n s xs x)
    (b : FirstFault g q d cap known path p n s xs y) : x = y := by
  induction a generalizing y with
  | nil => cases b; rfl
  | stop charge bad =>
    cases b with
    | stop other found =>
      cases charge.place other
      exact bad.unique found
    | next other clear _ =>
      cases charge.place other
      cases bad.unique clear
  | next charge clear _ ih =>
    cases b with
    | stop other bad =>
      cases charge.place other
      cases clear.unique bad
    | next _ _ more => exact ih more

theorem Revisit.unique {x y} (a : Revisit g q d cap known path p n s x)
    (b : Revisit g q d cap known path p n s y) : x = y := by
  cases p with
  | Rows i sp =>
    obtain ⟨_,_,read,left,rfl⟩ := a
    obtain ⟨_,_,get,right,rfl⟩ := b
    cases Option.some.inj (read.symm.trans get)
    rw [left.unique right]
  | _ =>
    obtain ⟨_,_,charge,left,rfl⟩ := a
    obtain ⟨_,_,other,right,rfl⟩ := b
    cases charge.place other
    rw [left.unique right]

private theorem no_failure {h} (closed : p ∉ path) (height : ExactHeight d p h)
    (paid : n + h ≤ cap.val)
    (failed : p ∈ path ∨ ∃ k, ExactHeight d p k ∧ cap.val < n + k) : False := by
  rcases failed with onPath|⟨k,exactK,over⟩
  · exact closed onPath
  rw [height.unique exactK] at paid
  exact (Nat.not_lt.mpr paid) over

theorem Traversal.unique {xs x y} (a : Traversal g q d cap path p n s xs known x)
    (b : Traversal g q d cap path p n s xs known y) : x = y := by
  induction a generalizing y with
  | reuse _ closed height paid =>
    cases b with
    | reuse => rfl
    | repeatFault _ failed _ => exact (no_failure closed height paid failed).elim
    | _ => contradiction
  | repeatFault _ failed why =>
    cases b with
    | reuse _ closed height paid => exact (no_failure closed height paid failed).elim
    | repeatFault _ _ other => rw [why.unique other]
    | _ => contradiction
  | exceeds _ charge over =>
    cases b with
    | exceeds _ other _ => rw [charge.place other]
    | first _ _ paid _ => exact (Nat.not_lt.mpr paid over).elim
    | _ => contradiction
  | first _ charge paid _ ih =>
    cases b with
    | first _ other _ rest =>
      cases charge.place other
      exact ih rest
    | exceeds _ _ over => exact (Nat.not_lt.mpr paid over).elim
    | _ => contradiction
  | done => cases b; rfl
  | stop _ ih =>
    cases b with
    | stop bad => exact ih bad
    | next ok _ => cases ih ok
  | next _ _ one more =>
    cases b with
    | stop bad => cases one bad
    | next ok rest =>
      cases one ok
      exact more rest

theorem FirstRefusal.unique {x y} (a : FirstRefusal g q d cap p x)
    (b : FirstRefusal g q d cap p y) : x = y :=
  TraceEnd.blocked.inj (Traversal.unique a b)

end RustM4.Structural
