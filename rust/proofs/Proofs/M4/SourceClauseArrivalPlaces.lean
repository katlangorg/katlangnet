import Proofs.M4.SourceClauseArrivalMove

/-! The root of every file stays clear of conditional arms, even
when used by several cached imports. A fresh file contributes its own
closed set above the old body and node tables. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceImage SourceImage.Imported
open SourceImage.Discovery SourceAdmission SourceAdmission.SourceBranches
open modules.acquire hiding Step

variable {g h v : graph.Graph} {i : graph.Instance}
  {l k : Loader} {o : Origin} {r out : reports.Reports} {units ids : List graph.Unit}
  {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}
  {B : graph.Instance → Prop} {N : graph.Node → Prop}

private def Held (o : Origin) (l : Loader) (g : graph.Graph) (units : List graph.Unit) : Prop :=
  ∃ B N, Zone g B N ∧ (∀ i, o.doc.root = some i → Clear g B i) ∧
    ∀ u ∈ units, ∃ s i, Recorded l.state u s ∧ s.root = some i ∧ Clear g B i

private theorem Held.move (prior : Held o l g units) (later : RetainedBy l k x)
    (back : Back g h) (next : ∀ {B N}, Zone g B N → Zone h B N) : Held o k h units := by
  obtain ⟨B,N,part,root,installed⟩ := prior
  refine ⟨B,N,next part,fun i eq => part.clear back (root i eq),fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,part.clear back good⟩

private theorem Held.flags {ps} (prior : Held o l g units) (later : RetainedBy l k x)
    (marks : SourceImage.Flags g ps h) : Held o k h units := by
  have move : ∀ {B N}, Zone g B N → Zone h B N ∧ ∀ i, Clear g B i → Clear h B i := by
    intro B N zone
    clear prior
    induction marks with
    | none => exact ⟨zone,fun _ => id⟩
    | next edit _ ih =>
      have next := ih (zone.mark edit)
      exact ⟨next.1,fun i clear => next.2 i (zone.clear (back_mark edit) clear)⟩
  obtain ⟨B,N,part,root,installed⟩ := prior
  obtain ⟨next,keep⟩ := move part
  refine ⟨_,_,next,fun i eq => keep i (root i eq),fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,keep i good⟩

private theorem Held.splice {node holder u s} (prior : Held o l g units)
    (later : RetainedBy l k x) (mem : u ∈ units)
    (entry : Recorded l.state u s) (known : s.root = some i)
    (edit : Replacement g h node holder i) : Held o k h units := by
  obtain ⟨B,N,part,root,installed⟩ := prior
  obtain ⟨t,j,read,same,good⟩ := installed u mem
  cases Option.some.inj (entry.2.symm.trans read.2)
  cases Option.some.inj (known.symm.trans same)
  have keep : ∀ i, Clear g B i → Clear h B i := by
    cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> exact fun _ => id
  refine ⟨B,N,part.splice good edit,fun i eq => keep _ (root i eq),fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,keep _ good⟩

private theorem issued {q : Request} {item : SourceImage.Resource}
    (prior : Held o l g units) (blank : containsRows g 0#usize []) (edges : Edges g)
    (later : RetainedBy l k (.Visit q.context q.literal))
    (added : ∀ u ∈ ids, u ∈ units ∨ (u = Imported.next l ∧ todo.length < tasks.length))
    (cap : Capacity g (spare 380 l))
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g q item)
    (step : Issued l g q item k h out todo tasks) : Held o k h ids := by
  cases step with
  | unchanged same =>
    have moved : Held o k h units := by
      rw [same]
      exact prior.move later (fun _ _ h => h) fun part => part.words _
    obtain ⟨B,N,part,root,installed⟩ := moved
    exact ⟨B,N,part,root,fun u mem =>
      installed u ((added u mem).resolve_right (fun eq => Nat.lt_irrefl _ eq.2))⟩
  | @child room text v s sources arena root a held left xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    have region := (ranges _ record) depth count room nested text response v log
      s sources saved clean low arena root a _ put
    have stay := put.appended.2.2.1
    obtain ⟨C,M,fresh,entry⟩ := zone read clean (.edges edges) blank ready.indexed ready.counted
      fit put.appended.1 put.appended.2.2.2 stay.2.2.1 region
      (List.getElem?_eq_some_iff.mp put.atRoot).choose
    have back : Back g arena := by
      apply back_of stay.2.2.1
      intro i x high get kind b hit
      exact source_fresh_bodies read ready.indexed fit blank put.appended.1 i x high get
        (.body b.body) (by rw [contents,kind]; exact List.mem_append_right _ (List.mem_map_of_mem hit))
    obtain ⟨B,N,part,rooted,installed⟩ := prior
    have both := (part.keep back stay).join fresh
    rw [tagged]
    have old : ∀ i, Clear g B i → Clear (tag arena (Imported.next l) root a) (fun j => B j ∨ C j) i :=
      fun i good => both.clear (back_mark put.tagged) ⟨.inl good.1,(part.clear back good).2⟩
    refine ⟨_,_,both.mark put.tagged,fun i eq => old i (rooted i eq),fun u mem => ?_⟩
    rcases added u mem with earlier | ⟨rfl,_⟩
    · obtain ⟨s,i,entry,known,good⟩ := installed u earlier
      obtain ⟨t,read,same⟩ := later.sources u s entry
      exact ⟨t,i,read,same.root.trans known,old _ good⟩
    exact ⟨_,root,record,rfl,both.clear (back_mark put.tagged) ⟨.inr entry.1,entry.2⟩⟩

private theorem after (prior : Held o l g units) (blank : containsRows g 0#usize []) (edges : Edges g)
    (before : Walking 380 o l g units (x :: todo)) (head : AtHead o l g x)
    (call : Loader.step l g r o.table x = .ok (k,h,out))
    (step : Effect o l g r units todo x k h out ids tasks) : Held o k h ids := by
  have later := step.retained before
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior.move later (fun _ _ h => h) fun part => part
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.flags later edits
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits files).2
    refine issued (q := requestAt l c y t) prior blank edges later (fetch_units fetch)
      before.loaded.state.reserve.graph ?_ (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty
  | @cached c y t word item u s id _ _ _ chosen _ entry root hit =>
    cases hit with
    | over => exact prior.move later (fun _ _ h => h) fun part => part
    | paid _ _ _ edit _ =>
      exact prior.splice later (files.rooted _ _ entry (by simp [root])) entry root edit
  | closed frame _ edit _ =>
    exact prior.splice later (files.rooted _ _ frame.entry (by simp [frame.root]))
      frame.entry frame.root edit

private theorem travelled (path : Journey 380 o l g r units tasks) : Held o l g units := by
  induction path with
  | beginAt first =>
    cases first with
    | @start t cap e h root a n prior names xs fit legal read clean stage region hit found init make
        built scan linked w stack =>
      obtain ⟨single,blocked,_⟩ := Expansion.ParserJobs.source_documents
      obtain ⟨index,budget⟩ := root_budget read stage.first
      obtain ⟨_,first,_,count,_⟩ := Lowering.start
      rw [Result.ok_injective (first.symm.trans stage.first)] at count
      have empty := ParserRoom.offsets stage.first
      have prior : OutsideArms e := by
        constructor
        · rw [List.length_eq_zero_iff.mp empty.bodies]
          exact nofun
        rw [List.length_eq_zero_iff.mp empty.members]
        exact nofun
      obtain ⟨part,inside⟩ := (prior% SourceSettlingSole Configured.SourceSettling.first_region)
        single blocked read hit fit stage
      have keep : Lowering.Keeps e.bodies.val h.bodies.val := by
        rw [List.length_eq_zero_iff.mp empty.bodies]
        simp [Lowering.Keeps]
      obtain ⟨B,N,zone,atRoot⟩ := zone read clean prior (Reserved.empty stage.first).rows
        index count budget stage.appended (stage.root.trans (congrArg Result.ok hit)) keep part inside
      have back : Back h o.graph := by
        apply back_of stage.ready.holds.2.2.1
        intro i x low get family
        obtain ⟨_,other,_⟩ := source_prelude_branches stage.install _ _ low get
        cases family.symm.trans other
      refine ⟨_,_,(zone.keep back stage.ready.holds).words names,fun i eq => ?_,by simp⟩
      cases Option.some.inj (hit.symm.trans eq)
      exact zone.clear back atRoot
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ head call step _ _ ih =>
    exact after (l := {l with work := w}) ih prev.registered.empty prev.access.edges
      (before.work _) head call step

private theorem slot {id} (zone : Zone g B N) (call : graph.Graph.slot g .Inferred = .ok (id,h)) :
    Zone h B N ∧ ∀ i, Clear g B i → Clear h B i := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have keep : Lowering.Keeps g.bodies.val v.val := by
    intro i a hit
    rwa [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  have back : Back g {g with bodies := v, next_identity := g.next_identity} := by
    refine back_of keep ?_
    intro i x high get kind
    change v.val[i.val]? = some x at get
    rw [Host.pushedAny push,List.getElem?_append_right high] at get
    cases List.mem_singleton.mp (List.mem_of_getElem? get)
    cases kind
  exact ⟨zone.keep back ⟨fun _ _ h => h,fun _ _ h => h,keep,fun _ _ h => h,
    fun _ _ h => h,fun _ _ h => h,.refl _,rfl⟩,fun i h => zone.clear back h⟩

theorem loaded_zone {t cap profile ops table policy d} {l : Loaded}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : acquire t d profile ops policy (some table) = .ok l) :
    ∃ B N, Zone l.program B N ∧ ∀ i, l.root = some i → Clear l.program B i := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨atRoot,_,_,fresh,atEnd⟩ := single.single.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
  obtain ⟨_,_,area,root,_⟩ := travelled path
  obtain ⟨zone,good⟩ := slot area fresh
  exact ⟨_,_,zone,fun i eq => good _ (root i (atRoot.symm.trans eq))⟩

end RustM4.Configured.SourceClauseArrival
