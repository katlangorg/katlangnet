import Proofs.M4.SourceScanEnter

/-! Termination of the declaration traversal with pending bodies.
The seen set counts all first visits. Only a live first visit reserves
a postorder slot. It moves from the stack to the log on completion. -/

namespace RustM4.SourceAdmission.Scan

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk
open Ownership (Aligned)

variable {g : graph.Graph} {d : Diagram} {r : Network} {s : Order} {w : Work}
  {jobs : List Task} {xs seen : List Part} {marks : Marks} {n : Nat}

def owed : List Task → Nat
  | [] => 0
  | .Enter _ :: tasks => owed tasks
  | .More .. :: tasks => owed tasks + 1

structure Running (g : graph.Graph) (r : Network) (s : Order) (seen : List Part)
    (jobs : List Task) : Prop where
  tables : Capacity s seen.length (count g seen)
  shared : ∃ repeated, Tracked r s.shared repeated
  stored : s.after.val ⊆ r.nodes
  paid : s.after.val.length + owed jobs ≤ seen.length

theorem traversal (plan : Plan g d r)
    (track : Tracked r marks seen) (stack : Stack w jobs)
    (queue : ParentGraph.State r seen jobs xs n)
    (safe : Post.Safe g d jobs) (log : Running g r s seen jobs) :
    ∃ z, Admit.Walk.visit g w s marks = .ok z ∧ Aligned z.heads ∧ z.after.val ⊆ r.nodes ∧
      z.after.val.length ≤ r.nodes.length := by
  generalize size : ParentGraph.rank r seen n = k
  induction k using Nat.strong_induction_on generalizing seen w s marks jobs xs n with
  | ind k ih =>
    have cap := plan.cap
    have length := track.bound
    have paid := log.paid
    cases queue with
    | @enter rest ps m p mem after width =>
      obtain ⟨depth,secure⟩ := safe
      rw [owed] at paid
      obtain ⟨u,take,tail⟩ := Stack.pop stack
      rw [Admit.Walk.visit,admission.order.traverse_loop,take,bind_ok]
      rcases mark_space cap track mem with ⟨_,used⟩|⟨_,j,put,extend⟩
      · obtain ⟨old,prior⟩ := log.shared
        obtain ⟨b,t,share,ok⟩ : ∃ b t, admission.order.fresh s.shared p = .ok (b,t) ∧
            ∃ ys, Tracked r t ys := by
          rcases mark_space cap prior mem with ⟨_,again⟩|⟨_,t,fresh,added⟩
          · exact ⟨_,_,again,_,prior⟩
          exact ⟨_,_,fresh,_,added⟩
        have lt : ParentGraph.rank r seen m < k := by unfold ParentGraph.rank at size ⊢; omega
        have next : Running g r {s with shared := t} seen rest :=
          ⟨⟨log.tables.before,log.tables.ids,log.tables.heads,log.tables.members,
            log.tables.length⟩,ok,log.stored,paid⟩
        simp only [uncurry_apply_pair,used,share,bind_ok,Bool.false_eq_true,↓reduceIte]
        exact ih _ lt track tail (.inspect after width) secure next rfl
      obtain ⟨t,v,step,valid,kept,shared,tasks⟩ := enter plan mem depth extend log.tables tail width
      simp only [uncurry_apply_pair,put,step,bind_ok,↓reduceIte]
      have lt := decrease_bound (n := m) plan.bounded mem extend
      rw [size] at lt
      have stored : t.after.val ⊆ r.nodes := by rw [kept]; exact log.stored
      have peers : ∃ ys, Tracked r t.shared ys := by rw [shared]; exact log.shared
      split at tasks
      next live =>
        exact ih _ lt extend tasks (.inspect (.more mem after) (by simpa))
          ⟨live,depth,secure⟩ (s := t) ⟨valid,peers,stored,by simp [kept,owed]; omega⟩ rfl
      have less : ParentGraph.rank r (seen ++ [p]) m < k := by
        unfold ParentGraph.rank at lt ⊢
        omega
      exact ih _ less extend tasks (.inspect after (by simp; omega)) secure
        (s := t) ⟨valid,peers,stored,by simp [kept]; omega⟩ rfl
    | inspect idle width =>
      cases idle with
      | nil =>
        exact ⟨s,Admit.Walk.done stack g s marks,log.tables.heads.ok,log.stored,by omega⟩
      | @more rest ps m p j mem after =>
        obtain ⟨live,depth,secure⟩ := safe
        have child := Structural.child (plan.arcs p mem).1 j
        simp only [List.length_cons] at width
        rw [owed] at paid
        cases edge : (r.children p)[j.val]? with
        | none =>
          rw [edge] at child
          obtain ⟨u,take,tail⟩ := Stack.pop stack
          obtain ⟨v,push,eq⟩ := RustM2.push s.after p (by omega)
          have lt : ParentGraph.rank r seen m < k := by
            unfold ParentGraph.rank at size ⊢
            unfold remaining at size
            omega
          have next : Running g r {s with after := v} seen rest := by
            refine ⟨⟨log.tables.before,log.tables.ids,log.tables.heads,log.tables.members,
              log.tables.length⟩,log.shared,?_,?_⟩
            · change v.val ⊆ r.nodes
              rw [eq]
              exact List.append_subset.mpr ⟨log.stored,by simpa⟩
            change v.val.length + owed rest ≤ seen.length
            rw [eq,List.length_append,List.length_singleton]
            omega
          rw [Admit.Walk.visit,admission.order.traverse_loop,take,bind_ok]
          simp only [uncurry_apply_pair,child,push,bind_ok]
          exact ih _ lt track tail (.inspect after (by omega)) secure next rfl
        | some e =>
          rw [edge] at child
          obtain ⟨u,step,tasks⟩ := follow stack child s marks (by omega)
          rw [step]
          obtain ⟨incAt,next,before⟩ := further edge (plan.bounded p mem)
          have lt : ParentGraph.rank r seen (m + remaining r p (inc j) + 1) < k := by
            unfold ParentGraph.rank remaining at size ⊢
            omega
          have found := List.mem_of_getElem? edge
          have hit := (plan.arcs p mem).2.mem_iff.mp found
          have under := (depth.drop hit).2.raise (Nat.sub_le ..)
          exact ih _ lt track tasks
            (.enter (plan.closed p mem e found) (.more mem after) (by simpa))
            ⟨under,live,depth,secure⟩ (s := s)
            ⟨log.tables,log.shared,log.stored,by simpa only [owed]⟩ rfl

end RustM4.SourceAdmission.Scan
