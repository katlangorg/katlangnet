import Proofs.M4.SourcePostTrail

/-! Follow the extracted stack on success. Its cursor still counts
every edge, including the edge to a body that was skipped. The depth
certificate follows the actual path from the wrapper. -/

namespace RustM4.SourceAdmission.Post

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk

variable {g : graph.Graph} {d : Diagram} {r : Network} {s z : Admit.Walk.Order}
    {seen xs ys : List Part} {w : Work} {jobs : List Task}

theorem walk {marks n} (parents : g.levels.val = []) (bounds : Remaining g)
    (cap : r.nodes.length + 2 ≤ Usize.max)
    (arcs : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p))
    (bounded : ∀ p ∈ r.nodes, (r.children p).length ≤ Usize.max)
    (closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes)
    (track : Tracked r marks seen) (stack : Stack w jobs)
    (queue : ParentGraph.State r seen jobs xs n)
    (safe : Safe g d jobs) (f : Progress (stopped g r) d seen ys jobs)
    (saved : s.after.val = ys.filter (available g))
    (run : Admit.Walk.visit g w s marks = .ok z) :
    ∃ out, Tour (stopped g r) seen xs out ∧ out.Nodup ∧
      Finishes (selected g r) z.after.val ∧ (out.filter (available g)).Perm z.after.val := by
  generalize size : ParentGraph.rank r seen n = k
  induction k using Nat.strong_induction_on generalizing seen w s marks jobs xs ys n with
  | ind k ih =>
    have length := track.bound
    cases queue with
    | @enter rest ps m p mem after width =>
      obtain ⟨depth,secure⟩ := safe
      obtain ⟨u,take,tail⟩ := Stack.pop stack
      rw [Admit.Walk.visit,admission.order.traverse_loop,take,bind_ok] at run
      rcases mark_space cap track mem with ⟨old,used⟩|⟨fresh,j,put,extend⟩
      · simp only [uncurry_apply_pair,used,bind_ok,Bool.false_eq_true,↓reduceIte] at run
        obtain ⟨⟨_,h⟩,_,run⟩ := returned run
        have lt : ParentGraph.rank r seen m < k := by unfold ParentGraph.rank at size ⊢; omega
        obtain ⟨out,path,result⟩ := ih _ lt track tail (.inspect after width) secure
          (f.again old) (s := {s with shared := h}) saved run rfl
        exact ⟨out,.skip old path,result⟩
      · simp only [uncurry_apply_pair,put,bind_ok,↓reduceIte] at run
        obtain ⟨⟨t,v⟩,enter,run⟩ := returned run
        obtain ⟨keep,tasks⟩ := entry parents bounds (arcs p mem).1 tail (by omega) enter
        have eq : t.after.val = ys.filter (available g) := by rw [keep,saved]
        have lt := decrease_bound (n := m) bounded mem extend
        rw [size] at lt
        split at tasks
        next live =>
          obtain ⟨out,path,result⟩ := ih _ lt extend tasks
            (.inspect (.more mem after) (by simpa)) ⟨live,depth,secure⟩ f.start eq run rfl
          refine ⟨out,.enter fresh ?_,result⟩
          simpa [ParentGraph.pending,destinations,stopped,live] using path
        next skipped =>
          have dead := Bool.eq_false_iff.mpr skipped
          have less : ParentGraph.rank r (seen ++ [p]) m < k := by
            unfold ParentGraph.rank at lt ⊢
            omega
          obtain ⟨out,path,result⟩ := ih _ less extend tasks
            (.inspect after (by simp; omega)) secure (skip_pending f dead)
            (s := t) (by simp [List.filter_append,dead,eq]) run rfl
          refine ⟨out,.enter fresh ?_,result⟩
          simpa [destinations,stopped,dead] using path
    | inspect idle width =>
      cases idle with
      | nil =>
        rw [Admit.Walk.done stack] at run
        cases Result.ok_injective run
        refine ⟨seen,.halt,track.unique,?_,?_⟩
        · rw [saved]
          exact restrict f.endAll.1
        rw [saved]
        exact f.endAll.2.filter _
      | @more rest ps m p j mem after =>
        obtain ⟨live,depth,secure⟩ := safe
        have same : (stopped g r).children p = r.children p := by simp [stopped,live]
        have child := Structural.child (arcs p mem).1 j
        simp only [List.length_cons] at width
        cases edge : (r.children p)[j.val]? with
        | none =>
          rw [edge] at child
          have ended := f.endNode (by rwa [same]) depth (by rw [same]; exact (arcs p mem).2)
          obtain ⟨u,take,tail⟩ := Stack.pop stack
          rw [Admit.Walk.visit,admission.order.traverse_loop,take,bind_ok] at run
          simp only [uncurry_apply_pair,child,bind_ok] at run
          obtain ⟨v,push,run⟩ := returned run
          have updated : v.val = (ys ++ [p]).filter (available g) := by
            rw [Access.Root.appended push,saved]
            simp [List.filter_append,live]
          have lt : ParentGraph.rank r seen m < k := by
            unfold ParentGraph.rank at size ⊢
            unfold remaining at size
            omega
          have empty : pending r p j = [] := by
            simp [ParentGraph.pending,List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp edge)]
          rw [empty,List.nil_append]
          exact ih _ lt track tail (.inspect after (by omega)) secure ended
            (s := {s with after := v}) updated run rfl
        | some e =>
          rw [edge] at child
          obtain ⟨u,step,tasks⟩ := follow stack child s marks (by omega)
          rw [step] at run
          obtain ⟨incAt,next,before⟩ := further edge (bounded p mem)
          have lt : ParentGraph.rank r seen (m + remaining r p (inc j) + 1) < k := by
            unfold ParentGraph.rank remaining at size ⊢
            omega
          have link : pending r p j = e.part :: pending r p (inc j) := by
            simp only [ParentGraph.pending,next,List.map_cons]
          have found := List.mem_of_getElem? edge
          have hit := (arcs p mem).2.mem_iff.mp found
          have under := (depth.drop hit).2.raise (Nat.sub_le ..)
          rw [link,List.cons_append]
          exact ih _ lt track tasks
            (.enter (closed p mem e found) (.more mem after) (by simpa))
            ⟨under,live,depth,secure⟩ (f.descend (by rwa [same]) hit incAt) saved run rfl

end RustM4.SourceAdmission.Post
