import Proofs.M4.DiscoverResponse

/-! Distinct load addresses in the extracted discovery scan, using
the pinned Aeneas vector and slice models. An emitted directive keeps
its row in the accounting until the end of the scan. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel modules.discover SourceImage.Discovery

namespace SourceLoadDistinct

open RustM3.Layout (inc inc_val)

variable {g : graph.Graph} {root : graph.Instance} {xs : List Job}
  {n : graph.Node} {e : graph.Expression} {es : List Ownership.Address}
  {s u : Scan} {k slots : Nat} {v : alloc.vec.Vec Load}

/-- The expanded records can be in visitation order. Apply Single to
their sublist in table order, then restore the order of the requests. -/
private theorem unique {rs : List Record} (one : Single g root)
    (live : ∀ r ∈ rs, Written g r ∧ Needed g root r.head) (once : rs.Nodup) :
    (requests rs root).Nodup := by
  have used : rs ⊆ table g := fun _ h => listed (live _ h).1
  obtain ⟨ds,perm,part⟩ := once.subperm used
  have valid := one ds part (fun r h => (live r (perm.subset h)).2)
  exact valid.perm ((perm.flatMap_right Record.below).cons _)

/-- The root request and every edge out of an expanded record occur
exactly once among the outstanding jobs and the expanded heads. -/
private def Accounted (g : graph.Graph) (root : graph.Instance) (jobs : List Job) : Prop :=
  ∃ rs : List Record, (∀ r ∈ rs, Written g r ∧ Needed g root r.head) ∧ rs.Nodup ∧
    (jobs ++ rs.map Record.head).Perm (requests rs root)

private theorem expand {r : Record} (one : Single g root) (item : Written g r)
    (prior : Accounted g root (r.head :: xs)) : Accounted g root (r.below ++ xs) := by
  obtain ⟨rs,live,once,order⟩ := prior
  have fresh : r ∉ rs := by
    intro hit
    have separate := (unique one live once).perm order.symm
    exact (List.nodup_cons.mp separate).1
      (List.mem_append_right _ (List.mem_map.mpr ⟨r,hit,rfl⟩))
  have here : Needed g root r.head := by
    have requested : r.head ∈ requests rs root := order.subset List.mem_cons_self
    rcases List.mem_cons.mp requested with first | other
    · rw [first]
      exact .start
    obtain ⟨a,seen,edge⟩ := List.mem_flatMap.mp other
    exact .next (live a seen).1 (live a seen).2 edge
  refine ⟨r :: rs,?_,.cons fresh once,?_⟩
  · intro a hit
    rcases List.mem_cons.mp hit with rfl | earlier
    · exact ⟨item,here⟩
    exact live a earlier
  rw [List.map_cons,List.append_assoc,requests,List.flatMap_cons]
  exact ((List.perm_middle.trans order).append_left r.below).trans List.perm_middle

/-- A cursor stands for the unvisited suffix of its source row.
The stored fallback of a dot contributes no request. -/
private def due (g : graph.Graph) : Job → List Job
  | .body b => [.body b]
  | .row m => [.row m]
  | .rest m i =>
    let edges := g.nodes.val[m.val]?.bind fun x => Ownership.children g x.term
    (edges.getD []).drop i.val |>.flatMap target

private def frontier (g : graph.Graph) (xs : List Job) (sites : alloc.vec.Vec Load) :=
  xs.flatMap (due g) ++ (sites.val.map Load.node).map Job.row

private theorem frontier_cons (j : Job) :
    frontier g (j :: xs) v = due g j ++ frontier g xs v := by
  simp only [frontier,List.flatMap_cons,List.append_assoc]

private theorem body_jobs (g : graph.Graph) (a : graph.Algorithm) :
    (contents g a).flatMap (due g) = contents g a := by
  have plain {α : Type} (f : α → Job) (items : List α)
      (h : ∀ x, due g (f x) = [f x]) :
      (items.map f).flatMap (due g) = items.map f := by
    induction items with
    | nil => rfl
    | cons x items ih => simp only [List.map_cons,List.flatMap_cons,h,ih,List.singleton_append]
  have rows (r : graph.Rows) : (rowJobs g r).flatMap (due g) = rowJobs g r :=
    plain Job.row _ (fun _ => rfl)
  have arms := plain armJob a.arms.val (fun _ => rfl)
  have props := plain (propJob g) a.properties.val (by intro m; unfold propJob; split <;> rfl)
  unfold contents
  split <;> simp only [List.flatMap_append,rows,arms,props]

private theorem suffix_at (read : g.nodes.val[n.val]? = some e)
    (order : Ownership.children g e.term = some es) (i : Usize) :
    due g (.rest n i) = (es.drop i.val).flatMap target := by
  simp [due,read,order]

private theorem descend_row (safe : Configured.Absent.Readable g) (one : Single g root)
    (read : g.nodes.val[n.val]? = some e) (prior : Accounted g root (.row n :: xs)) :
    Accounted g root (due g (nested n e.term) ++ xs) := by
  obtain ⟨edges,order,_⟩ := safe.terms e (List.mem_of_getElem? read)
  have head : (expression n edges e.term).head = .row n := by cases e.term <;> rfl
  have first : due g (.rest n 0#usize) = edges.flatMap target := by
    simp [suffix_at read order]
  have next : due g (nested n e.term) = (expression n edges e.term).below := by
    cases e.term
    case Block => rfl
    all_goals exact first
  rw [next]
  exact expand one (.row read order) (by rwa [head])

private theorem advance_cursor (safe : Configured.Absent.Readable g)
    (read : g.nodes.val[n.val]? = some e) (order : Ownership.children g e.term = some es)
    (i : Usize) : (operands n i es[i.val]?).flatMap (due g) = due g (.rest n i) := by
  obtain ⟨_,same,limit⟩ := safe.terms e (List.mem_of_getElem? read)
  have small : es.length ≤ Usize.max := by rwa [← Option.some.inj (same.symm.trans order)]
  rw [suffix_at read order]
  cases hit : es[i.val]? with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hit)]
    rfl
  | some x =>
    obtain ⟨inside,atI⟩ := List.getElem?_eq_some_iff.mp hit
    have edge : operands n i (some x) = target x ++ [.rest n (inc i)] := by
      obtain ⟨_,arg|p⟩ := x
      · rfl
      cases p <;> rfl
    have plain : (target x).flatMap (due g) = target x := by
      unfold SourceImage.Discovery.target
      split <;> rfl
    rw [edge,List.flatMap_append,plain,List.flatMap_singleton,suffix_at read order,
      inc_val _ (inside.trans_le small),List.drop_eq_getElem_cons inside,atI,List.flatMap_cons]

/-- Emission moves a row to the end of the frontier. Its children
are never scheduled, regardless of load form or waiting context. -/
private theorem emit {x : Load} (push : alloc.vec.Vec.push s.sites x = .ok v)
    (prior : Accounted g root (.row x.node :: frontier g xs s.sites)) :
    Accounted g root (frontier g xs v) := by
  have moved : frontier g xs v = frontier g xs s.sites ++ [.row x.node] := by
    simp only [frontier,Access.Root.appended push,List.map_append,List.map_singleton,
      List.append_assoc]
  obtain ⟨rs,live,once,order⟩ := prior
  refine ⟨rs,live,once,?_⟩
  rw [moved,List.append_assoc,List.singleton_append]
  exact List.perm_middle.trans order

private def Planned (g : graph.Graph) (root : graph.Instance) (s : Scan) (k : Nat) : Prop :=
  ∃ xs slots, Compact g xs k slots ∧ Holds s.work xs ∧ slots ≤ Usize.max ∧
    Accounted g root (frontier g xs s.sites)

private theorem advance {task : Task} (edges : Ownership.Edges g)
    (safe : Configured.Absent.Readable g) (one : Single g root)
    (plan : Compact g (job task :: xs) k slots) (work : Holds s.work xs)
    (room : slots ≤ Usize.max) (prior : Accounted g root (frontier g (job task :: xs) s.sites))
    (run : Scan.step s g task = .ok u) : ∃ m < k, Planned g root u m := by
  rw [frontier_cons] at prior
  unfold Scan.step at run
  cases task with
  | Body b c =>
    cases plan with
    | body read inside tail =>
      have space := inside.length
      have remaining := tail.length
      obtain ⟨_,call,after⟩ := body edges safe c read work (by omega)
      cases Result.ok_injective (run.symm.trans call)
      refine ⟨_,Nat.lt_succ_self _,_,_,inside.append tail,after,by omega,?_⟩
      rw [frontier,List.flatMap_append,body_jobs,List.append_assoc]
      exact expand one (.body read) prior
  | Row m c =>
    cases plan with
    | row read inside tail =>
      have remaining := tail.length
      have space := inside.length
      simp only [List.length_cons,List.length_nil] at space
      have rowCall : Scan.row s g m c = .ok u := run
      rw [Scan.row,(Admit.expr_iff ..).mpr read,bind_ok] at rowCall
      obtain ⟨args,test,rowCall⟩ := returned rowCall
      cases args with
      | none =>
        obtain ⟨_,call,after⟩ := descend c read test work (by omega)
        cases Result.ok_injective (run.symm.trans call)
        refine ⟨_,Nat.lt_succ_self _,_,_,inside.append tail,after,by omega,?_⟩
        rw [List.singleton_append,frontier_cons]
        exact descend_row safe one read prior
      | some =>
        obtain ⟨_,_,rowCall⟩ := returned rowCall
        obtain ⟨_,push,rowCall⟩ := returned rowCall
        cases Result.ok_injective rowCall
        exact ⟨_,by omega,_,_,tail,work,by omega,emit push prior⟩
  | Children m c i =>
    cases plan with
    | rest read order inside tail =>
      have space := inside.length
      have remaining := tail.length
      obtain ⟨_,call,after⟩ := cursor c i read order work (by omega)
      cases Result.ok_injective (run.symm.trans call)
      refine ⟨_,Nat.lt_succ_self _,_,_,inside.append tail,after,by omega,?_⟩
      rw [frontier,List.flatMap_append,advance_cursor safe read order,List.append_assoc]
      exact prior

private theorem walkSites (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (one : Single g root) (plan : Planned g root s k) (run : sites_loop g s = .ok v) :
    (v.val.map Load.node).Nodup := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    obtain ⟨xs,slots,todo,work,room,prior⟩ := plan
    cases xs with
    | nil =>
      rw [sites_loop,work.empty,bind_ok] at run
      cases Result.ok_injective run
      obtain ⟨rs,live,once,order⟩ := prior
      have all := (unique one live once).perm order.symm
      exact List.Nodup.of_map Job.row all.of_append_left
    | cons j xs =>
      obtain ⟨task,q,pop,rfl,rest⟩ := work.take
      rw [sites_loop,pop,bind_ok] at run
      obtain ⟨_,step,run⟩ := returned run
      obtain ⟨m,less,next⟩ := advance (s := {s with work := q}) edges safe one todo rest room prior step
      exact ih m less next run

/-- The existing graph storage bound covers the table, including
any disconnected rows. Only reachable records enter the scan plan. -/
private theorem tableFits (edges : Ownership.Edges g) : (table g).length ≤ Usize.max := by
  have space := edges.room.slots
  unfold Host.Storage.cells at space
  unfold table
  rw [List.length_append]
  apply (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)).trans
  simp only [Host.Storage.addresses,List.length_ofFn]
  omega

end SourceLoadDistinct

open SourceLoadDistinct

/-- Each physical load node occurs at most once in the returned scan,
including loads under waiting clauses and repeated uses of a URL. -/
theorem source_site_distinct {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (root : start.body.val < g.bodies.val.length)
    (one : Single g start.body)
    (scan : modules.discover.sites g key start = .ok xs) :
    (xs.val.map modules.discover.Load.node).Nodup := by
  have count := covered_by edges root one (List.Sublist.refl _) (fun _ mem _ => mem)
  obtain ⟨k,slots,plan,bound⟩ := count.compact safe
  have room := bound.trans (tableFits edges)
  obtain ⟨p,new,stack⟩ := Stack.fresh Task
  let c : modules.discover.Context := ⟨start.selected,none,none,start.level⟩
  have space := plan.length
  obtain ⟨q,put,work⟩ := stack.push (.Body start.body c)
    (by simp only [List.length_cons,List.length_nil] at space ⊢; omega)
  unfold c at put
  rw [sites,new,bind_ok,put,bind_ok] at scan
  refine walkSites edges safe one (k := k) ?_ scan
  exact ⟨_,slots,plan,⟨_,work,rfl⟩,room,[],by simp,by simp,.refl _⟩

end RustM4.SourceAdmission
