import Proofs.M4.First

/-! The declaration tracker uses the actual pre-order list and its own
per-identity index. Its held result describes the best rank across the
entire consumed prefix, including a tie with an earlier occurrence. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {s : admission.written.Shapes}
  {t : scope.Index graph.Instance} {ids : List graph.Instance}
  {seen os : List Occurrence} {prev : List admission.Conflict}
  {held : Option admission.Conflict}

theorem scan {it : Iter graph.Instance} (tail : Rest it ids)
    (ok : Aligned s.table) (ordered : List.Forall₂ (Stored g s) ids os)
    (appeared : ∀ b ∈ seen, Stored g s b.id b)
    (valid : Aligned t) (table : First seen t)
    (limit : t.entries.val.length + ids.length ≤ Usize.max) (best : Best prev held) :
    ∃ last, admission.declarations.Tracker.add_loop1 it ⟨s,t⟩ g held =
      .ok (selected (prev ++ differences seen os),⟨s,last⟩) ∧
        Aligned last ∧ First (seen ++ os) last := by
  induction ordered generalizing it t seen prev held with
  | nil =>
    rw [admission.declarations.Tracker.add_loop1,exhausted tail,bind_ok]
    exact ⟨t,by simp [differences,first_at best],valid,by simpa using table⟩
  | @cons i b is bs stored _ ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at limit
    obtain ⟨a,atI,same,_⟩ := stored.contents
    have read := (Admit.body_iff g i a).mpr atI
    have prior := append_prior appeared stored
    have next := lookup valid table b.identity
    rw [admission.declarations.Tracker.add_loop1,get,bind_ok]
    cases hit : reference seen b.identity with
    | none =>
      obtain ⟨u,put,good,first,len⟩ := missing valid table hit (by omega)
      obtain ⟨v,run,final,kept⟩ := ih rest prior good first (by omega) best
      rw [←stored.address] at put
      refine ⟨v,?_,final,by simpa using kept⟩
      simp [read,same,next,hit,put,differences,compareWith]
      exact run
    | some old =>
      have compared := compare ok (appeared old (occurred hit).1) stored
      have first := present table hit
      cases reason : difference old b with
      | none =>
        obtain ⟨u,run,final,kept⟩ := ih rest prior valid first (by omega) best
        refine ⟨u,?_,final,by simpa using kept⟩
        simp [read,same,next,hit,compared,reason,differences,compareWith]
        exact run
      | some field =>
        let conflict : admission.Conflict := ⟨old.id,i,field⟩
        obtain ⟨r,pick,leader⟩ := Written.more best conflict
        obtain ⟨u,run,final,kept⟩ := ih rest prior valid first (by omega) leader
        refine ⟨u,?_,final,by simpa using kept⟩
        unfold conflict at run pick
        simp [read,same,next,hit,compared,reason,differences,compareWith,pick]
        simpa [←stored.address] using run

theorem first_unchanged {it xs t u acc} (tail : Rest it xs)
    (pass : admission.declarations.Tracker.add_loop0 it t g acc = .ok u) :
    u.first = t.first := by
  induction xs generalizing it t with
  | nil =>
    rw [admission.declarations.Tracker.add_loop0,exhausted tail,bind_ok] at pass
    cases Result.ok_injective pass
    rfl
  | cons p xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.declarations.Tracker.add_loop0,get,bind_ok] at pass
    obtain ⟨_,_,pass⟩ := returned pass
    have f := ih rest pass
    exact f

theorem initialTracker :
    ∃ x, admission.declarations.Tracker.new = .ok x ∧ Aligned x.first ∧
      First [] x.first ∧ x.first.entries.val = [] ∧ Aligned x.exact.table := by
  obtain ⟨t,create,index,len,none⟩ := Ownership.empty graph.Instance
  refine ⟨⟨⟨RustM3.Names.blank,t⟩,t⟩,?_,index,?_,len,index⟩
  · simp [admission.declarations.Tracker.new,admission.written.Shapes.new,
      catalog.Catalog.new,RustM3.Names.blank,create]
  intro i id
  exact (none i 0#usize id).symm

theorem fromStored {acc} {order : admission.order.Order} {start filled}
    (repeatId : order.repeated = true)
    (new : admission.declarations.Tracker.new = .ok start)
    (fill : admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref order.after,0⟩ start g acc = .ok filled)
    (index : Aligned filled.exact.table)
    (packed : List.Forall₂ (Stored g filled.exact) order.before.val os) :
    admission.declarations.conflict g acc order = .ok (selected (differences [] os)) := by
  obtain ⟨x,make,valid,first,len,_⟩ := initialTracker
  cases Result.ok_injective (make.symm.trans new)
  have f := first_unchanged (rest_start _) fill
  have empty : filled.first.entries.val = [] := by rwa [f]
  have available : Aligned filled.first := by rwa [f]
  have blank : First [] filled.first := by rwa [f]
  have list : Rest (α := graph.Instance) ⟨alloc.vec.Vec.deref order.before,0⟩ order.before.val :=
    by simpa using rest_start (alloc.vec.Vec.deref order.before)
  obtain ⟨w,run,_⟩ := scan (g := g) list index packed (by simp) available blank
    (by simp [empty]) (show Best [] none from rfl)
  simp [admission.declarations.conflict,repeatId,make,admission.declarations.Tracker.add,
    core.slice.Slice.iter,fill,run]

theorem no_repeat {acc} {order : admission.order.Order} (flag : order.repeated = false)
    (disjoint : (os.map Occurrence.identity).Nodup) :
    admission.declarations.conflict g acc order = .ok (selected (differences [] os)) := by
  have none : ∀ (ys xs : List Occurrence), ((ys ++ xs).map Occurrence.identity).Nodup →
      differences ys xs = [] := by
    intro ys xs
    induction xs generalizing ys with
    | nil => intro; rfl
    | cons b bs ih =>
      intro h
      have miss : reference ys b.identity = none := by
        apply List.find?_eq_none.mpr
        intro a mem eq
        have key := beq_iff_eq.mp eq
        simp only [List.map_append,List.map_cons,List.nodup_append] at h
        exact h.2.2 _ (List.mem_map.mpr ⟨a,mem,key⟩) _ (List.mem_cons_self ..) rfl
      have tail := ih (ys ++ [b]) (by simpa using h)
      simp [differences,compareWith,miss,tail]
  rw [none [] os (by simpa using disjoint)]
  simp [admission.declarations.conflict,flag,selected,List.findSome?]

end RustM4.Written
