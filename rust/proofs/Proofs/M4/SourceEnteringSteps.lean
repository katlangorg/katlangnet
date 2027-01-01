import Proofs.M4.SourceSelectedDispatch
import Proofs.M4.SourceRegistered
import Proofs.M4.SourceIssuedWork
import Proofs.M4.SourceDocumentLoad

/-! The single steps of a load that starts with files. The first load proves its
steps together with the history of the graph since the main document. A selected
clause has no such history: the passes changed the program in between, and the
unit that owns the clause can be complete. Each call needs less than that. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n : reports.Reports}
  {inputs : modules.source.Inputs} {c : Context} {x : modules.discover.Load}
  {r : Request} {u : graph.Unit} {s : modules.source.Source} {id : graph.Instance}
  {todo : List Step} {item : SourceImage.Resource} {word : List U16}

set_option maxHeartbeats 850000 in
private theorem choose {key} (cycles : CycleRoom l.state)
    (targets : Resources.Complete g.names l.targets inputs.resources.val)
    (active : l.active.val.length = inputs.resources.val.length)
    (cached : l.cached.val.length = inputs.resources.val.length)
    (now : x.branch = none) (static : x.form = .Static key) : Dispatch l g n inputs c x := by
  obtain ⟨z,lookup,found⟩ := Ownership.indexed targets.table key 0#usize
  cases z with
  | none =>
    obtain ⟨out,run,_⟩ := Imported.refusal l n (Loading.origin l c x) .Target
    refine .refusal (out := out) ?_
    simp only [Loader.visit,Loader.spelling,now,static,bind_ok,uncurry_apply_pair,
      core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false,Loading.placed,
      lookup,run]
  | some t =>
    have entry := (found t).mp rfl
    obtain ⟨word,spell,choice⟩ := targets.sound _ _ entry
    obtain ⟨item,hit,_⟩ := choice
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have ai : t.index.val < l.active.val.length := by rwa [active]
    have ci : t.index.val < l.cached.val.length := by rwa [cached]
    have read := List.getElem?_eq_getElem ai
    have status : Loader.is_active l t.index = .ok l.active.val[t.index.val] := by
      simp only [Loader.is_active,RustM4.fetch,RustM2.deref_val,read,bind_ok]
    cases flag : l.active.val[t.index.val] with
    | true =>
      rw [flag] at status
      obtain ⟨out,run,_⟩ := Imported.refusal l n (Loading.origin l c x) (.Cycle t.url)
      refine .refusal (out := out) ?_
      simp only [Loader.visit,Loader.spelling,now,static,bind_ok,uncurry_apply_pair,
        core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false,Loading.placed,
        lookup,status,ite_true,run]
    | false =>
      rw [flag] at status read
      have chosen : Selected l g inputs x t word item :=
        ⟨⟨key,static,spell,entry⟩,targets.toEntries.read spell entry,hit,read⟩
      have get := List.getElem?_eq_getElem ci
      cases slot : l.cached.val[t.index.val] with
      | none =>
        rw [slot] at get
        cases stop : l.state.syntax_blocked with
        | true =>
          refine .refusal (out := n) ?_
          simp [Loader.visit,Loader.spelling,now,static,Loading.placed,lookup,status,
            RustM4.fetch,RustM2.deref_val,get,stop,missing]
        | false =>
          have fresh : Loading.NewTarget l t := by simp [Loading.NewTarget,read,get]
          exact .fresh chosen get (Loading.eager _ _ _ _ _ _ _ now static targets.table
            entry fresh stop _)
      | some v =>
        rw [slot] at get
        by_cases first : l.joining = 0#usize
        · refine .reuse chosen get ?_
          simp [Loader.visit,Loader.spelling,now,static,Loading.placed,lookup,status,
            RustM4.fetch,RustM2.deref_val,get,first]
        obtain ⟨b,_,result⟩ := cycles.cached (n := n) (c := c) targets.table now chosen get first
        cases b
        · exact .reuse chosen get result
        simp only [↓reduceIte] at result
        obtain ⟨_,run,_⟩ := result
        exact .refusal run

/-- A visit that is not deferred is refused, starts a file or uses a file of the cache. A clause
that belongs to a unit asks for a cycle first. -/
theorem entering_dispatch (cycles : CycleRoom l.state)
    (targets : Resources.Complete g.names l.targets inputs.resources.val)
    (active : l.active.val.length = inputs.resources.val.length)
    (cached : l.cached.val.length = inputs.resources.val.length) (now : x.branch = none) :
    Dispatch l g n inputs c x := by
  let site := Loading.origin l c {x with branch := none}
  have diagnostic (issue : modules.source.Issue) :
      ∃ out, reports.Reports.error n .Loading site (.Loading issue) = .ok out :=
    Configured.report _ _ _ _ _
  obtain ⟨_,runtime⟩ := diagnostic .Runtime
  obtain ⟨_,arity⟩ := diagnostic .Arity
  obtain ⟨_,literal⟩ := diagnostic .NonLiteral
  simp only [site,Loading.origin] at runtime arity literal
  cases form : x.form
  · exact choose cycles targets active cached now form
  all_goals
    have failed : ∃ out, Loader.visit l g n inputs c x = .ok (missing l,g,out) := by
      simp only [Loader.visit,Loader.spelling,now,bind_ok,uncurry_apply_pair,form,
        core.option.Option.is_none,Loading.placed,Loading.origin,runtime,arity,literal,
        Option.isNone,ite_true]
      exact ⟨_,rfl⟩
    obtain ⟨_,call⟩ := failed
    exact .refusal call

/-- A file of the cache is charged and joined, or refused by the limit. -/
theorem entering_hit (stack : Stack l.work todo) (atUnit : Recorded l.state u s)
    (root : s.root = some id) (site : AtSite g r.literal.node r.literal.holder)
    (room : l.state.splices.val.length < Usize.max) (parent : ParentRoom l.state r.context.owner)
    (limit : l.limits.aggregate.val < Usize.max) (n : reports.Reports) :
    ∃ k h out, cache.Loader.hit l g n r u = .ok (k,h,out) ∧ Reuse l g n r u s id k h out ∧
      Stack k.work todo := by
  have payment := charge l n r s.weight true limit
  have read := lookup atUnit
  split at payment
  · rename_i fits
    obtain ⟨bill,sum⟩ := payment
    obtain ⟨b,h,write,receipt,change⟩ := SourceImage.splice (a := charged l s.weight)
      r true atUnit.1 atUnit.2 root site room
    obtain ⟨splices,rfl,log⟩ := receipt
    let mid := {charged l s.weight with state := {(charged l s.weight).state with splices}}
    have space : ParentRoom mid.state r.context.owner := by
      rcases parent with top|⟨p,seen,bound⟩
      · exact .inl top
      exact .inr ⟨p,seen,bound⟩
    obtain ⟨k,link,add⟩ := append_direct space u
    have kept : k.work = mid.work ∧ k.state.aggregate = mid.state.aggregate := by
      generalize r.context.owner = owner at add
      cases add <;> exact ⟨rfl,rfl⟩
    have total : k.state.aggregate.val = l.state.aggregate.val + s.weight.val := by
      rw [kept.2]
      exact sum
    refine ⟨k,h,n,?_,.paid fits total ⟨splices,rfl,log⟩ change add,kept.1.symm ▸ stack⟩
    simp only [cache.Loader.hit,read,bind_ok,bill,uncurry_apply_pair,ite_true,write]
    rw [link,bind_ok]
  rename_i high
  obtain ⟨out,bill,report⟩ := payment
  refine ⟨_,_,_,?_,.over high report,stack⟩
  simp only [cache.Loader.hit,read,bind_ok,bill,uncurry_apply_pair,Bool.false_eq_true,ite_false]

/-- The end of a file joins it, and a clean file enters the cache. -/
theorem entering_finish {prior : Usize} (stack : Stack l.work todo) (atUnit : Recorded l.state u s)
    (root : s.root = some id) (site : AtSite g r.literal.node r.literal.holder)
    (room : l.state.splices.val.length < Usize.max)
    (active : l.active.val[r.target.index.val]? = some true)
    (slot : l.cached.val[r.target.index.val]? = some none)
    (space : l.state.sources.val.length < Usize.max) (ready : ChildrenReady l.state s.imports.val)
    (parent : ParentRoom l.state r.context.owner) (n : reports.Reports) :
    ∃ k h b, cache.Loader.finish l g n r u prior = .ok (k,h) ∧
      Receipt (cleared l r) b r u false ∧ Replacement g h r.literal.node r.literal.holder id ∧
      Publication b r u s n.errors prior k ∧ Stack k.work todo := by
  obtain ⟨b,h,write,receipt,change⟩ := SourceImage.splice (a := cleared l r)
    r false atUnit.1 atUnit.2 root site room
  have act := RustM3.update l.active r.target.index
  rw [active] at act
  simp only [alloc.vec.Vec.deref_mut] at act
  unfold cleared RustM3.write at write
  by_cases same : n.errors = prior
  · obtain ⟨splices,rfl,log⟩ := receipt
    let mid := {cleared l r with state := {l.state with splices}}
    have posted : Receipt (cleared l r) mid r u false := ⟨_,rfl,log⟩
    have entry : Recorded mid.state u s := atUnit
    obtain ⟨v,weight,call,closure⟩ := resolve (m := mid.state) space entry ready
    obtain ⟨back,update,save⟩ := edit entry
    have access := RustM3.update l.cached r.target.index
    rw [slot] at access
    simp only [alloc.vec.Vec.deref_mut] at access
    let next := publish mid r u s v weight
    have validParent : ParentRoom mid.state r.context.owner := by
      rcases parent with top|⟨t,record,count⟩
      · exact .inl top
      exact .inr ⟨t,record,count⟩
    have more : ParentRoom next.state r.context.owner :=
      validParent.completed_entry v weight entry
    obtain ⟨k,link,add⟩ := append_direct more u
    have kept : k.work = l.work := by
      have same : next.work = l.work := rfl
      generalize r.context.owner = owner at add
      cases add <;> exact same
    refine ⟨k,h,mid,?_,posted,change,.saved same closure add,kept.symm ▸ stack⟩
    simp only [mid] at call update
    simp only [cache.Loader.finish,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,act,
      write,same,bne_self_eq_false,Bool.false_eq_true,ite_false,cleared,call,update,save,access]
    erw [link,bind_ok]
  have kept : b.work = l.work := by
    obtain ⟨_,rfl,_⟩ := receipt
    rfl
  refine ⟨b,h,b,?_,receipt,change,.failed same,kept.symm ▸ stack⟩
  simp only [cache.Loader.finish,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,act,write,
    bne_iff_ne.mpr same,ite_true]

private theorem length_eq (text : Imported.Text) :
    Slice.len (alloc.vec.Vec.deref text) = alloc.vec.Vec.len text := by
  apply UScalar.eq_of_val_eq
  simp

set_option maxHeartbeats 850000 in
private theorem entering_response {text : Imported.Text} {room : Room} (units : List graph.Unit)
    (space : l.state.sources.val.length < Usize.max)
    (stack : Stack l.work todo) (active : l.active.val[r.target.index.val]? = some false)
    (holder : heldAt g r) (limit : l.limits.aggregate.val < Usize.max)
    (enough : Enough l g r room text todo) (n : reports.Reports) :
    ∃ k h out ids tasks,
      Loader.accept l g n r room (alloc.vec.Vec.deref text) = .ok (k,h,out) ∧
      Reply l g n r room text units todo k h out ids tasks ∧ Stack k.work tasks := by
  by_cases len : text.val.length ≤ 2097152
  case neg =>
    have long := Nat.lt_of_not_ge len
    obtain ⟨out,run,report⟩ := too_long (text := alloc.vec.Vec.deref text) l g n r room
      (by simpa only [RustM2.deref_val] using long)
    rw [length_eq] at report
    exact ⟨_,_,_,_,_,run,.length long report,stack⟩
  by_cases pay : l.state.aggregate.val + text.val.length ≤ l.limits.aggregate.val
  case neg =>
    obtain ⟨out,run,report⟩ := too_much (l := l) (text := alloc.vec.Vec.deref text)
      g n r room (by simpa only [RustM2.deref_val] using len) limit
      (by simpa only [RustM2.deref_val] using pay)
    rw [length_eq] at report
    exact ⟨_,_,_,_,_,run,.aggregate len pay report,stack⟩
  obtain ⟨site,atSite⟩ := origin l holder
  obtain ⟨tree,v,read,insert,result⟩ := accept (text := text) n room len limit pay space atSite
  let s := received r text tree site
  have saved : Saved l g r room text s v := ⟨len,pay,atSite,read,rfl,insert⟩
  have atUnit := (added (text := text) space insert).1
  by_cases clean : tree.diagnostics.errors.val = 0
  case neg =>
    obtain ⟨out,run,report⟩ := refusal (logged l text v) n r.site (.Invalid (next l))
    simp only [ite_eq_right clean,run,bind_ok,uncurry_apply_pair] at result
    exact ⟨_,_,_,_,_,result,.invalid saved clean report,stack⟩
  rw [ite_eq_left clean] at result
  by_cases fits : within s room.height
  case neg =>
    obtain ⟨mid,out,relayed,run,report⟩ := too_deep (l := logged l text v) atUnit fits g n r
    exact ⟨_,_,_,_,_,result.trans run,.deep saved clean fits relayed report,stack⟩
  obtain ⟨left,ready,chain,discover⟩ := enough s v saved clean fits
  have rooted := Option.isSome_iff_ne_none.mp (ParserRoom.clean_root read clean)
  obtain ⟨h,root,a,put⟩ := place (s := s) (next l) read rooted ready chain
  obtain ⟨xs,scan,capacity⟩ := discover h root a put
  obtain ⟨k,out,held,run,relayed,cost,state,order,_,prepared⟩ :=
    put.schedule (l := logged l text v) (r := r) atUnit rfl
      (History.base (resources := []) (start := g)) active fits stack scan capacity n
  exact ⟨_,_,_,_,_,result.trans run,
    .entered saved clean fits put prepared relayed cost scan state,order⟩

/-- A file that is not in the cache is refused, missing, or read and scheduled. -/
theorem entering_fetch (units : List graph.Unit) (space : l.state.sources.val.length < Usize.max)
    (stack : Stack l.work todo) (active : l.active.val[r.target.index.val]? = some false)
    (atIndex : inputs.resources.val[r.target.index.val]? = some item)
    (holder : heldAt g r) (index : Words.Indexed g.names)
    (limit : l.limits.aggregate.val < Usize.max) (enough : FetchRoom l g r item todo)
    (n : reports.Reports) :
    ∃ k h out ids tasks, Loader.fetch l g n inputs r = .ok (k,h,out) ∧
      Fetch l g n r item units todo k h out ids tasks ∧ Stack k.work tasks := by
  by_cases depth : r.context.depth.val < l.limits.depth.val
  case neg =>
    have over := Nat.le_of_not_gt depth
    obtain ⟨out,run,report⟩ := refusal l n r.site (.Depth r.target.url l.limits.depth)
    rw [Loading.depth l g inputs r n over,run,bind_ok]
    exact ⟨_,_,_,units,_,rfl,.depth over report,stack⟩
  by_cases count : l.state.requests.val.length < l.limits.count.val
  case neg =>
    have over := Nat.le_of_not_gt count
    obtain ⟨out,run,report⟩ := refusal l n r.site (.Count r.target.url l.limits.count)
    rw [Loading.count l g inputs r n depth over,run,bind_ok]
    exact ⟨_,_,_,units,_,rfl,.count depth over report,stack⟩
  obtain ⟨room,nest,result⟩ := Loading.request l g inputs r n depth count item atIndex
  cases room with
  | none =>
    obtain ⟨out,run,report⟩ := refusal l n r.site (.Nested r.target.url)
    simp only [run,bind_ok,uncurry_apply_pair] at result
    exact ⟨_,_,_,units,_,result,.nested depth count nest report,stack⟩
  | some room =>
    obtain ⟨v,push,run⟩ := result
    have safe := enough depth count room nest
    cases resp : item.response <;> rw [resp] at safe run
    case Source text =>
      obtain ⟨k,h,out,ids,tasks,call,answer,work⟩ :=
        entering_response (l := sent l v) units space stack active holder limit (safe v push) n
      refine ⟨k,h,out,ids,tasks,run.trans call,.request depth count nest push ?_,work⟩
      rw [resp]
      exact .source answer
    case Failed detail =>
      obtain ⟨code,names,out,intern,added,stop,report⟩ :=
        failed (n := n) (sent l v) r detail index safe
      unfold sent at stop
      simp only [intern,stop,bind_ok,uncurry_apply_pair] at run
      refine ⟨_,_,_,units,_,run,.request depth count nest push ?_,stack⟩
      rw [resp]
      exact .failed added report
    case Cancelled =>
      refine ⟨_,_,_,units,_,run,.request depth count nest push ?_,stack⟩
      rw [resp]
      exact .cancelled

/-- A source that a fetch adds is open, imports nothing and has no closure. Its root is stored. -/
def Opened (h : graph.Graph) (t : modules.source.Source) : Prop :=
  t.completed = false ∧ t.imports.val = [] ∧ t.closure.val = [] ∧
    ∀ i, t.root = some i → i.val < h.bodies.val.length

private def Answered (l k : Loader) (h : graph.Graph) : Prop :=
  k.state.requests = l.state.requests ∧
  ∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧ extra.length ≤ 1 ∧
    ∀ t ∈ extra, Opened h t

private theorem stored {v : Sources} {room : Room} {text : Imported.Text} (requests : k.state.requests = l.state.requests)
    (entry : Saved l g r room text s v) (sources : k.state.sources = v) : Answered l k h := by
  refine ⟨requests,[s],by rw [sources,entry.table],le_rfl,?_⟩
  intro t hit
  rw [List.mem_singleton.mp hit,entry.entry]
  exact ⟨rfl,rfl,rfl,fun _ no => nomatch no⟩

private theorem rooted_table {v : Sources} {room : Room} {text : Imported.Text} (entry : Saved l g r room text s v)
    (root : graph.Instance) :
    (replace (logged l text v).state (next l) (installed g (next l) s root)).sources.val =
      l.state.sources.val ++ [installed g (next l) s root] := by
  have fit : v.val.length ≤ Usize.max := v.property
  rw [entry.table,List.length_append,List.length_singleton] at fit
  have index : (position (next l)).val = l.state.sources.val.length := by
    rw [position_val,next_val (l := l) fit,Nat.add_sub_cancel]
  change (RustM3.write v (position (next l)) (installed g (next l) s root)).val = _
  rw [RustM3.write_val,index,entry.table,List.set_append_right _ _ le_rfl]
  simp

private theorem after_reply {room : Room} {text : Imported.Text} {out : reports.Reports}
    {units ids : List graph.Unit} {tasks : List Step}
    (step : Reply l g n r room text units todo k h out ids tasks) : Answered l k h := by
  cases step with
  | length | aggregate => exact ⟨rfl,[],by simp [missing]⟩
  | invalid entry _ _ | deep entry _ _ _ _ => exact stored rfl entry rfl
  | @entered s _ _ arena root a _ _ _ _ entry _ _ put _ _ _ _ state =>
    rw [state]
    refine ⟨rfl,_,rooted_table entry root,le_rfl,?_⟩
    intro t hit
    rw [List.mem_singleton.mp hit]
    have blank : s.completed = false ∧ s.imports.val = [] ∧ s.closure.val = [] := by
      rw [entry.entry]
      exact ⟨rfl,rfl,rfl⟩
    refine ⟨blank.1,blank.2.1,blank.2.2,?_⟩
    intro i same
    cases Option.some.inj same
    simpa only [tag,Lowering.put,RustM3.write_val,List.length_set] using
      (List.getElem?_eq_some_iff.mp put.atRoot).choose

/-- What a fetch does to the list of files. -/
theorem entering_sources {out : reports.Reports} {units ids : List graph.Unit} {tasks : List Step}
    (step : Fetch l g n r item units todo k h out ids tasks) :
    (∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧ extra.length ≤ 1 ∧
      ∀ t ∈ extra, Opened h t) ∧
    k.state.sources.val.length + l.state.requests.val.length ≤
      l.state.sources.val.length + k.state.requests.val.length := by
  cases step with
  | depth | count | nested => exact ⟨⟨[],by simp [missing]⟩,le_rfl⟩
  | @request _ _ _ _ _ _ v _ _ _ log answer =>
    have done : Answered (sent l v) k h := by
      generalize item.response = resp at answer
      cases answer with
      | source reply => exact after_reply reply
      | failed | cancelled => exact ⟨rfl,[],by simp [missing,cancelled]⟩
    obtain ⟨requests,extra,table,short,initial⟩ := done
    refine ⟨⟨extra,table,short,initial⟩,?_⟩
    rw [table,requests]
    simp only [sent,log,List.length_append,List.length_singleton]
    omega

end RustM4.Configured.SourceEntering
