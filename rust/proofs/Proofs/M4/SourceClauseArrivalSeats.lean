import Proofs.M4.SourceClauseArrivalOriginal
import Proofs.M4.SourceClauseArrivalPlaces

/-! A clause level cannot be entered before its family. Trace the source
of each newly queued entry through the first scope construction. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering SourceAdmission
open SourceAdmission.SourceBranches SourceImage

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {B : graph.Instance → Prop} {N : graph.Node → Prop}
  {i q : graph.Instance} {x : graph.Algorithm}

private def WaitingFor (i q : graph.Instance) (s : scope.Scopes) (xs : Ownership.Jobs) : Prop :=
  (hasParent s q → hasParent s i) ∧
  ∀ e, scope.Task.Enter e ∈ xs → e.body = q → hasParent s i

private theorem queued {e : scope.Entry} {a : graph.Algorithm} {rows jobs}
    (zone : Zone g B N) (child : Child g q) (live : B e.body)
    (bound : (g.bodies.val.flatMap RowStorage.branches).count q.val ≤ 1)
    (get : g.bodies.val[i.val]? = some x) (hit : q.val ∈ RowStorage.branches x)
    (read : g.bodies.val[e.body.val]? = some a) (task : adopted g e rows a jobs)
    (d) (mem : scope.Task.Enter d ∈ jobs) (eq : d.body = q) : i = e.body := by
  unfold adopted at task
  split at task
  · obtain ⟨size,all⟩ := task
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    have low : n < a.arms.val.length := size ▸ (List.getElem?_eq_some_iff.mp at_).choose
    obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = n := ⟨Usize.ofNatCore n (by
      have := a.arms.property
      scalar_tac),rfl⟩
    cases Option.some.inj (at_.symm.trans (all w _ (List.getElem?_eq_getElem low)))
    exact UScalar.eq_of_val_eq (Absent.Bill.located RowStorage.branches bound get read hit
      (List.mem_map.mpr ⟨_,List.getElem_mem low,congrArg (·.val) eq⟩))
  obtain ⟨_,_,rfl⟩ := task
  unfold orderTasks at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
      cases eq
    obtain ⟨m,has,made⟩ := List.mem_filterMap.mp mem
    unfold propertyTask at made
    obtain ⟨a',stored,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made <;> cases made
    change a'.body = q at eq
    exact (zone.property _ _ live read _ has _ stored (eq.symm ▸ child)).elim
  obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
  cases eq

private theorem travelled_tasks {base math xs ys}
    (zone : Zone g B N) (child : Child g q)
    (bound : (g.bodies.val.flatMap RowStorage.branches).count q.val ≤ 1)
    (get : g.bodies.val[i.val]? = some x) (hit : q.val ∈ RowStorage.branches x)
    (start : Initial s g p base math) (begun : WaitingFor i q s xs)
    (pending : ∀ y ∈ xs, (prior% SourceLocatingArea Configured.SourceLocating.Due) B N y)
    (path : Prefix g p s xs t ys) : WaitingFor i q t ys := by
  induction path with
  | refl => exact begun
  | @next u v y ts us earlier event ih =>
    have due := ((prior% SourceLocatingArea Configured.SourceLocating.trace) zone.area
      ((prior% SourceLocatingArea Configured.SourceLocating.begun) start) pending earlier).2
    have first := due _ List.mem_cons_self
    have rest : WaitingFor i q u ts :=
      ⟨ih.1,fun e mem => ih.2 e (List.mem_cons_of_mem _ mem)⟩
    cases event with
    | shared | present | last => exact rest
    | child =>
      refine ⟨rest.1,fun e mem => ?_⟩
      simp only [List.mem_cons,reduceCtorEq,false_or] at mem
      exact rest.2 e mem
    | @occurrence m a l r _ next read free here continued record =>
      have keep := record.retains free here
      obtain ⟨_,_,levels⟩ := record.levels
      refine ⟨fun h => keep.levels _ (rest.1 ?_),fun e mem eq => ?_⟩
      · obtain ⟨x,at_,used⟩ := h
        rw [levels] at at_
        by_cases same : r.owner = q
        · subst q
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).choose] at at_
          cases Option.some.inj at_
          exact ⟨_,here,used⟩
        rw [List.getElem?_set_ne fun h => same (UScalar.eq_of_val_eq h)] at at_
        exact ⟨_,at_,used⟩
      rcases List.mem_cons.mp mem with rfl | old
      · unfold continues at continued
        split at continued
        · next b form =>
          obtain ⟨a',_,link⟩ := Option.map_eq_some_iff.mp continued
          have same : b = q := by
            unfold below at link
            split at link <;> cases link <;> exact eq
          exact (zone.block _ _ first read _ form (same.symm ▸ child)).elim
        cases continued
      exact keep.levels _ (rest.2 e old eq)
    | @openLevel e a l outer _ jobs slot _ registered =>
      obtain ⟨keep,entered⟩ := registered.retains slot
      obtain ⟨_,_,_,_,_,levels,_,work⟩ := registered.placed
      refine ⟨fun h => keep.levels _ ?_,fun d mem eq => ?_⟩
      · by_cases two : e.body = q
        · exact ih.2 e List.mem_cons_self two
        apply rest.1
        obtain ⟨x,at_,used⟩ := h
        rw [levels] at at_
        by_cases one : container u e = q
        · subst q
          rw [List.getElem?_set_self (by
            rw [List.length_set]
            exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)] at at_
          cases Option.some.inj at_
          exact ⟨_,slot.ancestor,used⟩
        rw [List.getElem?_set_ne fun h => one (UScalar.eq_of_val_eq h),
          List.getElem?_set_ne fun h => two (UScalar.eq_of_val_eq h)] at at_
        exact ⟨_,at_,used⟩
      rcases List.mem_append.mp mem with new | old
      · rw [queued zone child first bound get hit slot.body work d new eq]
        exact entered
      exact keep.levels _ (rest.2 d old eq)

theorem family_seats {t cap profile ops table policy d} {l : Loaded} (input : Schedule.Input l)
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : acquire t d profile ops policy (some table) = .ok l) : FamilySeats l := by
  obtain ⟨B,N,zone,atRoot⟩ := loaded_zone fit legal read clean call
  obtain ⟨one,_,live⟩ := Expansion.ParserJobs.source_documents
  have guard := on_acquire (Expansion.supplied_of_occurrences one live) fit legal read clean call
  obtain ⟨_,run,_,origins,_⟩ := first_build input
  have once := (SourceScheduledReports.separated Expansion.ParserJobs.source_parser_actions input).arms
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,image,_⟩ := input
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,top,kind,_⟩,⟨_,_,group,other,_⟩,_⟩ :=
    Idle.acquired_catalogue image
  intro s built i x get family b hit used
  cases Result.ok_injective (run.symm.trans built)
  obtain ⟨_,_,u,t,_,start,_,_,_,history,_,_,_,_,_,_,_,flags⟩ := origins
  have child : Child l.program b.body := ⟨x,List.mem_of_getElem? get,family,b,hit,rfl⟩
  obtain ⟨y,at_,branch⟩ := guard.arms _ (List.mem_of_getElem? get) family _ hit
  have off : ¬hasParent u b.body := by
    obtain ⟨_,_,_,_,_,blank,_,_,levels⟩ := start.levels
    rintro ⟨z,entry,present⟩
    rw [levels] at entry
    by_cases two : l.prelude.math.val = b.body.val
    · rw [two] at group
      cases Option.some.inj (at_.symm.trans group)
      cases branch.symm.trans other
    by_cases one : l.prelude.owner.val = b.body.val
    · rw [one] at top
      cases Option.some.inj (at_.symm.trans top)
      cases branch.symm.trans kind
    rw [List.getElem?_set_ne two,List.getElem?_set_ne one] at entry
    cases List.eq_of_mem_replicate (List.mem_of_getElem? entry)
    exact present blank
  have last : hasParent t b.body → hasParent t i := by
    cases atRoot' : l.root with
    | none =>
      rw [atRoot'] at history
      change t = u at history
      rw [history]
      exact fun h => (off h).elim
    | some j =>
      rw [atRoot'] at history
      obtain ⟨a,_,path⟩ := history
      obtain ⟨good,clear⟩ := atRoot _ atRoot'
      refine (travelled_tasks zone child (List.nodup_iff_count_le_one.mp once _)
        get (List.mem_map_of_mem hit) start ⟨fun h => (off h).elim,?_⟩ ?_ path).1
      · intro e mem eq
        cases List.mem_singleton.mp mem
        change j = b.body at eq
        exact (clear (eq.symm ▸ child)).elim
      intro e mem
      cases List.mem_singleton.mp mem
      exact good
  obtain ⟨_,entry,active⟩ := used
  obtain ⟨_,prev,same⟩ := (prior% SourceEnteringPaid Configured.SourceEntering.paired)
    flags _ _ entry
  obtain ⟨_,found,alive⟩ := last ⟨_,prev,by rw [same] at active; exact active⟩
  obtain ⟨_,new,eq⟩ := (prior% SourceEnteringOrigins Configured.SourceEntering.paired)
    flags _ _ found
  exact ⟨_,new,by rw [eq]; exact alive⟩

end RustM4.Configured.SourceClauseArrival
