import Proofs.M4.SourcePostTrail

/-! Follow the extracted stack on success. Its cursor still counts
every edge, including the edge to a body that was skipped. The depth
certificate follows the actual path from the wrapper. -/

namespace RustM4.SourceAdmission.Post

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk

variable {g : graph.Graph} {d : Diagram} {r : Network} {s z : Admit.Walk.Order}
    {seen xs ys : List Part} {w : Work} {jobs : List Task}

private theorem shared_update {p : Part} {i j : Marks} {b : Bool}
    (cap : r.nodes.length + 2 ≤ Usize.max) (mem : p ∈ r.nodes)
    (start : ∃ ps, Tracked r i ps) (call : admission.order.fresh i p = .ok (b,j)) :
    (∃ ps, Tracked r j ps) ∧ (∀ q, Marked j q ↔ Marked i q ∨ q = p) := by
  obtain ⟨ps,track⟩ := start
  rcases mark_space cap track mem with ⟨old,used⟩|⟨_,m,put,extend⟩
  · rw [used] at call
    cases Result.ok_injective call
    refine ⟨⟨ps,track⟩,fun q => ⟨Or.inl,?_⟩⟩
    rintro (hit|rfl)
    · exact hit
    exact (track.reads _).mpr old
  rw [put] at call
  cases Result.ok_injective call
  exact ⟨⟨_,extend⟩,fun q => by simp [Marked,extend.reads,track.reads]⟩

/-- Count repeats on the stopped walk before filtering the encounter
sequence. A second visit to a pending body writes its mark too. -/
theorem tables_free {marks n} (parents : g.levels.val = [])
    (free : ∀ i a, .Body i ∈ r.nodes → g.bodies.val[i.val]? = some a → a.parent = none)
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
      Finishes (selected g r) z.after.val ∧ (out.filter (available g)).Perm z.after.val ∧
      ((∃ ps, Tracked r s.shared ps) → (∃ ps, Tracked r z.shared ps) ∧
        Crossings (stopped g r) seen xs out s.shared z.shared) := by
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
        obtain ⟨⟨_,h⟩,mark,run⟩ := returned run
        have lt : ParentGraph.rank r seen m < k := by unfold ParentGraph.rank at size ⊢; omega
        obtain ⟨out,path,one,done,same,count⟩ := ih _ lt track tail (.inspect after width) secure
          (f.again old) (s := {s with shared := h}) saved run rfl
        refine ⟨out,.skip old path,one,done,same,fun before => ?_⟩
        obtain ⟨more,added⟩ := shared_update cap mem before mark
        obtain ⟨final,counts⟩ := count more
        exact ⟨final,counts.skipped path old added⟩
      · simp only [uncurry_apply_pair,put,bind_ok,↓reduceIte] at run
        obtain ⟨⟨t,v⟩,enter,run⟩ := returned run
        obtain ⟨keep,shared,tasks⟩ := enter_free parents
          (fun _ _ eq hit => free _ _ (eq ▸ mem) hit) (arcs p mem).1 tail (by omega) enter
        have eq : t.after.val = ys.filter (available g) := by rw [keep,saved]
        have lt := decrease_bound (n := m) bounded mem extend
        rw [size] at lt
        split at tasks
        next live =>
          obtain ⟨out,path,one,done,same,count⟩ := ih _ lt extend tasks
            (.inspect (.more mem after) (by simpa)) ⟨live,depth,secure⟩ f.start eq run rfl
          rw [shared] at count
          refine ⟨out,.enter fresh ?_,one,done,same,fun before => ?_⟩
          · simpa [ParentGraph.pending,destinations,stopped,live] using path
          obtain ⟨final,counts⟩ := count before
          exact ⟨final,.added fresh
            (by simpa [ParentGraph.pending,destinations,stopped,live] using counts) rfl⟩
        next skipped =>
          have dead := Bool.eq_false_iff.mpr skipped
          have less : ParentGraph.rank r (seen ++ [p]) m < k := by
            unfold ParentGraph.rank at lt ⊢
            omega
          obtain ⟨out,path,one,done,same,count⟩ := ih _ less extend tasks
            (.inspect after (by simp; omega)) secure (skip_pending f dead)
            (s := t) (by simp [List.filter_append,dead,eq]) run rfl
          rw [shared] at count
          refine ⟨out,.enter fresh ?_,one,done,same,fun before => ?_⟩
          · simpa [destinations,stopped,dead] using path
          obtain ⟨final,counts⟩ := count before
          exact ⟨final,.added fresh (by simpa [destinations,stopped,dead] using counts) rfl⟩
    | inspect idle width =>
      cases idle with
      | nil =>
        rw [Admit.Walk.done stack] at run
        cases Result.ok_injective run
        refine ⟨seen,.halt,track.unique,?_,?_,fun h => ⟨h,.empty _ _ _⟩⟩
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

theorem walk_tables {marks n} (parents : g.levels.val = []) (bounds : Remaining g)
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
      Finishes (selected g r) z.after.val ∧ (out.filter (available g)).Perm z.after.val ∧
      ((∃ ps, Tracked r s.shared ps) → (∃ ps, Tracked r z.shared ps) ∧
        Crossings (stopped g r) seen xs out s.shared z.shared) :=
  tables_free parents (fun _ _ _ hit => noParent_of_bounds parents bounds hit)
    cap arcs bounded closed track stack queue safe f saved run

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
  obtain ⟨out,path,one,done,same,_⟩ :=
    walk_tables parents bounds cap arcs bounded closed track stack queue safe f saved run
  exact ⟨out,path,one,done,same⟩

end RustM4.SourceAdmission.Post
