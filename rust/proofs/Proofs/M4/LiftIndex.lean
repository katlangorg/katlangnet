import Proofs.M4.ArmHeads
import Proofs.M4.FinalLookup

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g r : graph.Graph} {s : scope.Scopes}

theorem extend_heads (kept : g.patterns.val <+: r.patterns.val)
    {id ps} (data : NamesAt g id ps) : NamesAt r id ps := by
  obtain ⟨suffix,eq⟩ := kept
  have more {j : Nat} {v} (h : g.patterns.val[j]? = some v) :
      r.patterns.val[j]? = some v := by
    have inside := (List.getElem?_eq_some_iff.mp h).choose
    rw [←eq,List.getElem?_append_left inside,h]
  obtain ⟨v,read,tree⟩ := data
  refine ⟨v,more read,?_⟩
  generalize v.val = top at tree ⊢
  induction tree with
  | empty => exact .empty
  | @node p tail children below rest head _ _ first second =>
    apply Patterns.Expansion.node _ first second
    unfold Patterns.Contents at head ⊢
    cases how : Patterns.child p with
    | none => simpa [how] using head
    | some i =>
      rw [how] at head
      obtain ⟨v,location,content⟩ := head
      exact ⟨v,more location,content⟩

theorem Directory.grow (known : Directory g s) (kept : g.patterns.val <+: r.patterns.val) :
    Directory r s := by
  intro i
  have old := known i
  split
  next marked =>
    rw [ite_eq_left marked] at old
    obtain ⟨ps,forms,lookup⟩ := old
    exact ⟨ps,extend_heads kept forms,lookup⟩
  next missing =>
    rw [ite_eq_right missing] at old
    exact old

theorem stable_size {p xs u ys} (path : Prefix g p s xs u ys) :
    u.indexed.val.length = s.indexed.val.length := by
  induction path with
  | refl => rfl
  | next _ ev ih =>
    cases ev with
    | shared | present | last | child => exact ih
    | occurrence _ _ _ _ record => rw [record.index,ih]
    | openLevel _ _ registered => simp [registered.signatures,ih]

theorem ready_heads {p base math i a} (initial : Initial s g p base math)
    {u} (path : Prefix g p s (firstTask p i a) u [])
    (valid : Aligned u.captures) (known : Directory g u)
    (retained : g.patterns.val <+: r.patterns.val)
    {sizes} (formed : List.Forall₂ (HeadWidth r) u.order.val sizes)
    (room : u.captures.entries.val.length + sizes.sum ≤ Usize.max) :
    ∃ t, scope.Scopes.complete u r = .ok t ∧ Updated r u t u.order.val ∧
      ∀ (id : graph.Instance) (l : scope.Level) (b : graph.Algorithm), id ∈ u.order.val →
        u.levels.val[id.val]? = some l → r.bodies.val[id.val]? = some b →
          ∃ ps, NamesAt r (chosenHead l b) ps ∧ ∀ n, scope.Scopes.completed t r id n =
            .ok (pick (chosenHead l b) (chosenHead l b) n (ps.filterMap named)) := by
  have size := stable_size path
  have fit : u.indexed.val.length ≤ r.patterns.val.length := by
    rw [size,initial.flags]
    exact retained.length_le
  obtain ⟨t,run,ok,state⟩ := update valid (known.grow retained) fit formed room
  have arms := ((Protected.initial initial).trace path).all
  exact ⟨t,run,state,fun _ _ _ mem level body => completed ok arms state level body mem⟩

end RustM4.Ownership
