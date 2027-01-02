import Proofs.M4.SourceClauseArrivalTrail

/-! Lift the existing second-load plan with records of its changes and
separation of all outstanding write locations, including completions. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel
open SourceEntering SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

variable {source a g h : graph.Graph} {l k : Loader} {n out : reports.Reports}
  {table : modules.source.Inputs} {body : graph.Instance}
  {r : Request} {u : graph.Unit} {item : SourceImage.Resource}
  {todo tasks : List Step} {x : Step} {most : Nat}

private def Apart (a : graph.Graph) (tasks : List Step) :=
  ∀ y ∈ tasks, Outside a (SourceBranches.directive y)

private theorem fetched {ids} (one : OneDocument)
    (p : Running table body most l g (.Visit r.context r.literal :: todo))
    (trail : Trail source a g (futureSlots l)) (away : Apart a (.Visit r.context r.literal :: todo))
    (step : Fetch l g n r item [] todo k h out ids tasks) :
    Trail source a h (futureSlots k) ∧ Apart a tasks := by
  have cap := p.reserve.graph
  have tail : Apart a todo := fun y hit => away y (List.mem_cons_of_mem _ hit)
  cases step with
  | depth | count | nested => exact ⟨trail,tail⟩
  | @request width _ _ _ _ _ v depth count fit log answer =>
    have sent := sent_slots count log
    rw [← sent_cost count log 380] at cap
    have paid : Trail source a g (futureSlots (Imported.sent l v)) := trail.spend (by omega)
    generalize fromItem : item.response = response at answer
    cases answer with
    | failed names _ => exact ⟨paid.words names.old,tail⟩
    | cancelled => exact ⟨paid,tail⟩
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate => exact ⟨paid,tail⟩
      | @invalid s sources _ saved | @deep s sources _ _ saved =>
        have less := saved_slots saved
        exact ⟨paid.spend (q := futureSlots (logged (Imported.sent l v) text sources)) (by omega),tail⟩
      | @entered s sources out arena root b left held k xs saved clean low put _ _ _ scan eq =>
        have ranges := (prior% SourceEnteringWalk Configured.SourceEntering.children) one p r item
        have region := ranges depth count width fit text fromItem v log s sources saved clean low
          arena root b left put
        obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        rw [←same] at read
        have budget := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        have keep := put.appended.2.2.1
        constructor
        · rw [eq]
          refine Trail.mark (trail.append p.access p.stored read clean ready.indexed budget put.appended.1 keep ?_)
            put.tagged
          change futureSlots (logged (Imported.sent l v) text sources) + _ + 301 ≤ _
          have := saved_slots saved
          rw [RustM2.deref_val,same]
          omega
        intro y mem
        rcases List.mem_append.mp mem with new | old
        · obtain ⟨z,at_,rfl⟩ := List.mem_map.mp new
          have seen := (source_site_reachable region.edges region.readable scan z at_).1
          have high : g.nodes.val.length ≤ z.node.val := region.fresh _ seen
          refine ⟨trail.grows.1.trans high,fun m sel => trail.grows.2.trans ?_⟩
          apply Nat.le_of_not_gt
          intro early
          have holder := holder_before_mark put.tagged (source_load_holder scan z at_ m sel)
          exact Nat.not_lt_of_ge high ((source_earlier_holder p.access.edges keep).1 m _ early holder).2
        rcases List.mem_cons.mp old with rfl | old
        · exact away (.Visit r.context r.literal) List.mem_cons_self
        exact tail y old

private theorem cached {s id}
    (trail : Trail source a g (futureSlots l)) (fresh : Outside a r.literal)
    (free : LoadedRows.Unassigned g id)
    (step : Reuse l g n r u s id k h out) : Trail source a h (futureSlots k) := by
  cases step with
  | over => exact trail
  | paid _ amount receipt edit edge =>
    obtain ⟨_,rfl,_⟩ := receipt
    obtain ⟨lim,req,_⟩ := direct_fields edge
    have low := spare_after_charge (l := l) (k := k) 380 lim req (by omega)
    have same : Imported.remaining k = Imported.remaining l := by
      simp only [Imported.remaining,lim,req]
      rfl
    exact (trail.splice fresh free edit).spend (by unfold futureSlots; omega)

private theorem closed {b s id errors before}
    (trail : Trail source a g (futureSlots l)) (fresh : Outside a r.literal)
    (free : LoadedRows.Unassigned g id)
    (receipt : Receipt (cleared l r) b r u false)
    (edit : Replacement g h r.literal.node r.literal.holder id)
    (save : Publication b r u s errors before k) : Trail source a h (futureSlots k) := by
  obtain ⟨_,rfl,_⟩ := receipt
  cases save with
  | failed => exact trail.splice fresh free edit
  | saved _ _ edge =>
    obtain ⟨lim,req,_,_,agg,_⟩ := direct_fields edge
    simp only [futureSlots,spare,Imported.remaining,lim,req,agg]
    exact trail.splice fresh free edit

private theorem advance (one : OneDocument)
    (p : Running table body most l g (x :: todo)) (stack : Stack l.work todo)
    (trail : Trail source a g (futureSlots l)) (away : Apart a (x :: todo))
    (roots : FreeRoots l.state g) (n : reports.Reports) :
    ∃ k h out tasks, Loader.step l g n table x = .ok (k,h,out) ∧
      Trail source a h (futureSlots k) ∧ Apart a tasks ∧ FreeRoots k.state h ∧ Stack k.work tasks := by
  have sources := (prior% SourceEnteringWalk Configured.SourceEntering.Running.sources) p
  have aggregate := (prior% SourceEnteringWalk Configured.SourceEntering.Running.aggregate) p
  have tail : Apart a todo := fun y hit => away y (List.mem_cons_of_mem _ hit)
  have fresh := away x List.mem_cons_self
  cases x with
  | Complete r u prior =>
    obtain ⟨owner,reads,⟨s,id,entry,_,root,_⟩,_⟩ := p.waits _ List.mem_cons_self
    obtain ⟨_,_,_,marked,free⟩ := p.aligned
    have active := (marked r.target.index).mp List.mem_cons_self
    have vacant := free r.target.index List.mem_cons_self
    obtain ⟨k,h,b,run,receipt,edit,save,work⟩ := entering_finish (r := r) (prior := prior)
      stack entry root ((prior% SourceEnteringWalk Configured.SourceEntering.Reads.site) reads)
      p.booked.room.2 active vacant sources
      ((prior% SourceEnteringWalk Configured.SourceEntering.imported) p entry)
      (p.booked.parent p.imports fun no => owner.resolve_left no) n
    exact ⟨k,h,n,todo,by rw [Loader.step,run,bind_ok]; rfl,closed trail fresh
        (roots _ _ _ entry root) receipt edit save,tail,
        roots.closed entry receipt edit save,work⟩
  | Visit c y =>
    obtain ⟨owner,reads⟩ := p.waits _ List.mem_cons_self
    cases tag : y.branch with
    | some w =>
      obtain ⟨k,h,delay,_⟩ := postpone (reads.clause w tag) p.booked.room.1 y c
      obtain ⟨out,run⟩ := delayed_visit tag delay table n
      obtain ⟨_,_,marks,_⟩ := flag_write delay
      obtain ⟨_,rfl⟩ := Loading.pending tag run
      exact ⟨_,_,_,todo,run,trail.flags marks,tail,roots.flags marks,stack⟩
    | none =>
      have route : Dispatch l g n table c y := entering_dispatch ⟨p.imports,p.booked.room.2⟩
        p.targets p.aligned.1 p.aligned.2.1 tag
      cases route with
      | refusal call => exact ⟨_,_,_,todo,call,trail,tail,roots,stack⟩
      | @fresh t word item sel empty call =>
        let q := requestAt l c y t
        have ranges := (prior% SourceEnteringWalk Configured.SourceEntering.children) one p q item
        have enough := p.reserve.fetch_room allocation_rate region_rate ranges
        obtain ⟨k,h,out,ids,tasks,run,step,work⟩ := entering_fetch (r := q) [] sources stack sel.idle
          sel.atIndex reads.holder p.reserve.graph.graph.indexed aggregate enough n
        obtain ⟨after,new⟩ := fetched one p trail away step
        exact ⟨_,_,_,tasks,call.trans run,after,new,roots.fetch p.reserve.graph step,work⟩
      | @reuse t word item u sel hit call =>
        obtain ⟨s,_,id,entry,_,root,_,_,_⟩ := p.registry.files.lookup _ _ hit
        change Reads g (requestAt l c y t).literal at reads
        obtain ⟨k,h,out,run,step,work⟩ := entering_hit (r := requestAt l c y t) stack entry root
          ((prior% SourceEnteringWalk Configured.SourceEntering.Reads.site) reads) p.booked.room.2
          (p.booked.parent p.imports fun no => owner.resolve_left no) aggregate n
        exact ⟨_,_,_,todo,call.trans run,cached trail fresh (roots _ _ _ entry root) step,
          tail,roots.cached step,work⟩

private def Following (source a : graph.Graph) (table : modules.source.Inputs) (body : graph.Instance)
    (most : Nat) (l : Loader) (g : graph.Graph) (_ : reports.Reports) (tasks : List Step) :=
  Running table body most l g tasks ∧ Trail source a g (futureSlots l) ∧ Apart a tasks ∧
    FreeRoots l.state g ∧ SourceScheduledSettlement.Reads g

private theorem next (one : OneDocument) : Imported.Next table (Following source a table body most) := by
  rintro l g n x todo ⟨p,trail,away,roots,reads⟩ live w pop stack
  obtain ⟨k,h,out,tasks,run,ready,work,less⟩ := entering_next one l g n x todo p live w pop stack
  obtain ⟨k',h',out',tasks',run',after,new,roots',work'⟩ := advance one (p.work w) stack trail away roots n
  cases Result.ok_injective (run.symm.trans run')
  cases (prior% SourceEnteringFirst Configured.SourceEntering.one_stack) work work'
  have all := (prior% SourceReachedSettlementReads Configured.SourceReachedSettlement.step)
    _ g n table x ⟨Nat.zero_le _,p.reserve.graph.graph.indexed,reads⟩ _ run
  exact ⟨_,_,_,_,run,⟨ready,after,new,roots',all.2.2⟩,work,less⟩

/-- Strengthen the existing plan at its initial state, and follow exactly the
same successful steps and stack contents. -/
theorem plan (one : OneDocument) (p : Running table body most l g tasks)
    (trail : Trail source a g (futureSlots l))
    (away : ∀ y ∈ tasks, Outside a (SourceBranches.directive y))
    (roots : FreeRoots l.state g) (reads : SourceScheduledSettlement.Reads g) :
    Plan table (fun _ h => ∃ cost, Trail source a h cost ∧ SourceScheduledSettlement.Reads h)
      l g n tasks (Following source a table body most) where
  initial w _ := ⟨p.work w,trail,away,roots,reads⟩
  step := next one
  ordinary _ _ _ state := ⟨_,state.2.1,state.2.2.2.2⟩
  interrupted _ _ _ _ _ state _ := ⟨_,state.2.1,state.2.2.2.2⟩

end RustM4.Configured.SourceClauseArrival
