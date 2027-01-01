import Proofs.M4.SourceEnteringStock
import Proofs.M4.SourceEnteringStored
import Proofs.M4.HostLayout

/-! The second load, step by step. The first load proves its steps together with the
history of the graph since the main document. Here the graph was changed by the
passes in between, so the invariant keeps what the next step reads and no history:
stored addresses, room in every list, and the files that the cache names. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

variable {l k b : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {table : modules.source.Inputs} {c : Context} {x : modules.discover.Load}
  {r : Request} {u : graph.Unit} {s : modules.source.Source} {id body : graph.Instance}
  {todo tasks : List Step} {item : SourceImage.Resource} {rs : List SourceImage.Resource}
  {word : List U16} {prior : Usize} {most : Nat}

/-- No list of nodes, members or bodies becomes shorter. -/
structure Grown (g h : graph.Graph) : Prop where
  nodes : g.nodes.val.length ≤ h.nodes.val.length
  members : g.members.val.length ≤ h.members.val.length
  bodies : g.bodies.val.length ≤ h.bodies.val.length

/-- The addresses that the visit of a call uses. -/
structure Reads (g : graph.Graph) (x : modules.discover.Load) : Prop where
  node : x.node.val < g.nodes.val.length
  holder : ∀ m, x.holder = some m → m.val < g.members.val.length
  clause : ∀ w, x.branch = some w → w.body.val < g.bodies.val.length

/-- A file whose end is still scheduled: it is open and was not joined yet. -/
structure Unfinished (rs : List SourceImage.Resource) (l : Loader) (r : Request)
    (u : graph.Unit) : Prop where
  file : ∃ s id, Recorded l.state u s ∧ s.completed = false ∧ s.root = some id ∧
    Canonical rs l s r.target
  first : ¬∃ e ∈ l.state.splices.val, e.unit = u

/-- What a scheduled task needs when its turn comes. -/
def Waits (rs : List SourceImage.Resource) (l : Loader) (g : graph.Graph) : Step → Prop
  | .Visit c x => Known l.state c.owner ∧ Reads g x
  | .Complete r u _ => Known l.state r.context.owner ∧ Reads g r.literal ∧ Unfinished rs l r u

/-- What the lists of the loader can still receive, with what they hold. -/
def due (l : Loader) (todo : List Step) : Nat :=
  l.state.deferred.val.length + l.state.splices.val.length + (todo.length + spare 380 l)

/-- The limits of a loader are those of the host's table. -/
def Limited (table : modules.source.Inputs) (l : Loader) : Prop :=
  l.limits.count.val = min table.limits.count.val 256 ∧
    l.limits.aggregate.val = min table.limits.aggregate.val 8388608

/-- The state between two steps of a load. The first load starts in it as well, so its end
says what the second load finds. -/
structure Running (table : modules.source.Inputs) (body : graph.Instance) (most : Nat)
    (l : Loader) (g : graph.Graph) (todo : List Step) : Prop where
  targets : Resources.Complete g.names l.targets table.resources.val
  registry : Registry table l
  aligned : SourceLoadSlots.Aligned table.resources.val.length l todo
  shelf : Shelf l.state
  imports : ExactImports l.state
  roots : ∀ u s i, Recorded l.state u s → s.root = some i → i.val < g.bodies.val.length
  booked : Booked 380 l todo
  reserve : Reserve 380 l g todo
  stored : Stored g
  access : GraphAccess g
  slots : SlotRoom g (futureSlots l)
  spelling : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load"))
  waits : ∀ x ∈ todo, Waits table.resources.val l g x
  inside : body.val < g.bodies.val.length
  owners : ∀ q ∈ l.state.deferred.val, Known l.state q.owner
  few : due l todo ≤ most
  limits : Limited table l

private theorem Reads.later (p : Reads g x) (grow : Grown g h) : Reads h x :=
  ⟨p.node.trans_le grow.nodes,fun m sel => (p.holder m sel).trans_le grow.members,
    fun w tag => (p.clause w tag).trans_le grow.bodies⟩

private theorem Reads.site (p : Reads g r.literal) :
    AtSite g r.literal.node r.literal.holder := by
  cases sel : r.literal.holder with
  | none => exact p.node
  | some m => exact p.holder m sel

private theorem Unfinished.later (p : Unfinished rs l r u) (keys : k.targets = l.targets)
    (keep : ∀ s, Recorded l.state u s → ∃ t, Recorded k.state u t ∧ t.completed = s.completed ∧
      t.root = s.root ∧ t.url = s.url ∧ t.text = s.text)
    (log : ∀ e ∈ k.state.splices.val, e ∈ l.state.splices.val ∨ e.unit ≠ u) :
    Unfinished rs k r u := by
  obtain ⟨⟨s,i,read,waiting,root,key⟩,first⟩ := p
  obtain ⟨t,now,done,same,url,text⟩ := keep s read
  refine ⟨⟨t,i,now,done.trans waiting,same.trans root,?_⟩,?_⟩
  · refine ⟨?_,key.url.trans url.symm,?_⟩
    · rw [keys,url]
      exact key.key
    rw [text]
    exact key.reply
  rintro ⟨e,mem,unit⟩
  rcases log e mem with old|new
  · exact first ⟨e,old,unit⟩
  exact new unit

private theorem Waits.later {y : Step} (p : Waits rs l g y) (grow : Grown g h)
    (present : ∀ j, Present l.state j → Present k.state j)
    (files : ∀ r u n, y = .Complete r u n → Unfinished rs l r u → Unfinished rs k r u) :
    Waits rs k h y := by
  cases y with
  | Visit c x => exact ⟨p.1.later present,p.2.later grow⟩
  | Complete r u n =>
    exact ⟨p.1.later present,p.2.1.later grow,files r u n rfl p.2.2⟩

private theorem spliced_grown {node holder} (edit : Replacement g h node holder id) :
    Grown g h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    exact ⟨by simp [set],le_rfl,le_rfl⟩
  | some =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    exact ⟨le_rfl,by simp [set],le_rfl⟩

private theorem spliced_names {node holder} (edit : Replacement g h node holder id) :
    h.names = g.names := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> rfl

private theorem longer {α : Type} {xs ys : List α} (keep : Lowering.Keeps xs ys) :
    xs.length ≤ ys.length := by
  by_contra high
  have low := Nat.lt_of_not_le high
  exact absurd (List.getElem?_eq_some_iff.mp (keep _ _ (List.getElem?_eq_getElem low))).choose
    (Nat.lt_irrefl _)

private theorem marked_grown {i unit} (edit : Marked g h i unit) : Grown g h := by
  obtain ⟨_,_,_,rfl,set⟩ := edit
  exact ⟨le_rfl,le_rfl,by simp [set]⟩

private theorem Grown.trans {v : graph.Graph} (p : Grown g h) (q : Grown h v) : Grown g v :=
  ⟨p.nodes.trans q.nodes,p.members.trans q.members,p.bodies.trans q.bodies⟩

private theorem preserved_grown (keep : Preserved g h) : Grown g h :=
  ⟨longer keep.1,longer keep.2.1,longer keep.2.2.1⟩

private theorem flagged {ps i j} (marks : SourceImage.Flags g ps h)
    (stored : Stored g) (slots : SlotRoom g i) (cap : Capacity g j) :
    Stored h ∧ SlotRoom h i ∧ Capacity h j ∧ Grown g h := by
  induction marks with
  | none => exact ⟨stored,slots,cap,le_rfl,le_rfl,le_rfl⟩
  | next edit _ ih =>
    obtain ⟨ready,links⟩ := Imported.marked cap.graph edit
    obtain ⟨a,b,c,grow⟩ := ih (stored.mark edit) (slots.mark edit)
      ⟨ready,by rw [links]; exact cap.links⟩
    exact ⟨a,b,c,(marked_grown edit).trans grow⟩

private theorem Running.sources (p : Running table body most l g todo) :
    l.state.sources.val.length < Usize.max := by
  have platform := RustM3.Driver.platform
  have le := p.shelf.sources
  have req := p.booked.requests
  omega

private theorem Running.aggregate (p : Running table body most l g todo) :
    l.limits.aggregate.val < Usize.max := by
  have platform := RustM3.Driver.platform
  have size := p.booked.size
  omega

private theorem Running.parent {y : Step} {owner : graph.Unit}
    (p : Running table body most l g (y :: todo)) (known : Known l.state owner) :
    ParentRoom l.state owner :=
  p.booked.parent p.imports fun no => known.resolve_left no

private theorem popped (same : Imported.remaining k = Imported.remaining l) (y : Step)
    (todo : List Step) : rank k todo < rank l (y :: todo) := by
  simp [rank,same]

/-- A visit that is refused or hits a limit only sets a flag. -/
private theorem Running.refused (p : Running table body most l g (.Visit c x :: todo)) :
    Running table body most (missing l) g todo ∧
      rank (missing l) todo < rank l (.Visit c x :: todo) := by
  have stack := p.reserve.stack
  rw [List.length_cons] at stack
  have space : todo.length + spare 380 l ≤ Usize.max := by omega
  refine ⟨⟨p.targets,p.registry.move rfl rfl rfl rfl,p.aligned,p.shelf.move rfl rfl le_rfl,
    p.imports.move rfl rfl,p.roots,p.booked.spend rfl rfl le_rfl (Nat.le_succ _),
    ⟨p.reserve.graph,space⟩,p.stored,p.access,p.slots,p.spelling,?_,p.inside,p.owners,
    (Nat.add_le_add_left (by rw [List.length_cons]; exact Nat.add_le_add_right (Nat.le_succ _) _)
      _).trans p.few,p.limits⟩,popped rfl _ _⟩
  intro y mem
  exact (p.waits y (List.mem_cons_of_mem _ mem)).later ⟨le_rfl,le_rfl,le_rfl⟩ (fun _ hit => hit)
    fun _ _ _ _ wait => wait.later rfl (fun s read => ⟨s,read,rfl,rfl,rfl,rfl⟩) fun _ mem => .inl mem

/-- A call that is put off belongs to the file that is visited. -/
private theorem put_off {w} (delay : Loader.defer l g w x c = .ok (k,h)) :
    ∀ q ∈ k.state.deferred.val, q ∈ l.state.deferred.val ∨ q.owner = c.owner := by
  unfold Loader.defer at delay
  obtain ⟨_,_,delay⟩ := returned delay
  split at delay
  · obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective delay)
    exact fun _ mem => .inl mem
  obtain ⟨⟨_,_⟩,_,delay⟩ := returned delay
  obtain ⟨v,push,delay⟩ := returned delay
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective delay)
  intro q mem
  change q ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  exact mem.imp_right fun eq => by rw [eq]

/-- A call in a waiting clause is put off. -/
private theorem Running.deferred {w} (p : Running table body most l g (.Visit c x :: todo))
    (tag : x.branch = some w) (stack : Stack l.work todo) (n : reports.Reports) :
    ∃ k h out, Loader.visit l g n table c x = .ok (k,h,out) ∧ Running table body most k h todo ∧
      Stack k.work todo ∧ rank k todo < rank l (.Visit c x :: todo) := by
  obtain ⟨owner,reads⟩ := p.waits _ List.mem_cons_self
  obtain ⟨k,h,delay,count⟩ := postpone (reads.clause w tag) p.booked.room.1 x c
  obtain ⟨out,run⟩ := delayed_visit tag delay table n
  obtain ⟨_,_,marks,_⟩ := flag_write delay
  have added := put_off delay
  obtain ⟨d,rfl⟩ := Loading.pending tag run
  obtain ⟨stored,slots,cap,grow⟩ := flagged marks p.stored p.slots p.reserve.graph
  have names := marks.fields.1
  have space := p.reserve.stack
  rw [List.length_cons] at space
  refine ⟨_,_,_,run,⟨by rw [names]; exact p.targets,p.registry.move rfl rfl rfl rfl,p.aligned,
    p.shelf.move rfl rfl le_rfl,p.imports.move rfl rfl,
    fun u s i read root => (p.roots u s i read root).trans_le grow.bodies,
    p.booked.spend rfl rfl le_rfl ?_,⟨cap,?_⟩,stored,p.access.flags marks,slots,
    by rw [names]; exact p.spelling,?_,p.inside.trans_le grow.bodies,?_,?_,p.limits⟩,stack,
    popped rfl _ _⟩
  · change d.val.length + l.state.splices.val.length ≤ _
    change d.val.length ≤ _ at count
    omega
  · change todo.length + spare 380 l ≤ _
    omega
  · intro y mem
    exact (p.waits y (List.mem_cons_of_mem _ mem)).later grow (fun _ hit => hit)
      fun _ _ _ _ wait => wait.later rfl (fun s read => ⟨s,read,rfl,rfl,rfl,rfl⟩)
        fun _ mem => .inl mem
  · intro q mem
    rcases added q mem with old|same
    · exact p.owners q old
    rw [same]
    exact owner
  have few := p.few
  unfold due at few
  rw [List.length_cons] at few
  change d.val.length ≤ _ at count
  change d.val.length + l.state.splices.val.length + (todo.length + spare 380 l) ≤ most
  omega

/-- A splice of a file that the loader knows. -/
private theorem spliced {node holder} {i j : Nat} (p : Running table body most l g todo)
    (inside : id.val < g.bodies.val.length) (edit : Replacement g h node holder id)
    (slots : SlotRoom g i) (cap : Capacity g j) :
    Stored h ∧ GraphAccess h ∧ SlotRoom h i ∧ Capacity h j := by
  obtain ⟨edges,safe⟩ := source_splice_access p.access.edges p.access.safe inside edit
  exact ⟨p.stored.splice edit,⟨edges,safe⟩,slots.splice edit,cap.splice edit⟩

/-- A file of the cache is joined, or the aggregate limit refuses it. -/
private theorem Running.hit (p : Running table body most l g (.Visit r.context r.literal :: todo))
    (stack : Stack l.work todo) (found : l.cached.val[r.target.index.val]? = some (some u))
    (n : reports.Reports) :
    ∃ k h out, cache.Loader.hit l g n r u = .ok (k,h,out) ∧ Running table body most k h todo ∧
      Stack k.work todo ∧ rank k todo < rank l (.Visit r.context r.literal :: todo) := by
  obtain ⟨owner,reads⟩ := p.waits _ List.mem_cons_self
  obtain ⟨s,_,id,entry,done,root,_,_,_⟩ := p.registry.files.lookup _ _ found
  obtain ⟨k,h,out,run,step,work⟩ := entering_hit stack entry root reads.site p.booked.room.2
    (p.parent owner) p.aggregate n
  have cached := cached_reuse p.registry.files step
  have booked := p.booked.reuse step
  have slots := source_reuse_slots (todo := todo) p.aligned step
  have imports := p.imports.reuse p.shelf.events entry done step
  refine ⟨k,h,out,run,?_,work,?_⟩
  · cases step with
    | over => exact p.refused.1
    | paid _ amount receipt edit edge =>
      have inside := p.roots _ _ _ entry root
      obtain ⟨splices,rfl,log⟩ := receipt
      have shelf := (p.shelf.move (q := (charged l s.weight).state) rfl rfl le_rfl).receipt
        (k := {charged l s.weight with state := {(charged l s.weight).state with splices}})
        entry owner ⟨splices,rfl,log⟩
      obtain ⟨after,present⟩ := shelf.direct edge
      obtain ⟨lim,req,keys,dir,_,spl,put,keep⟩ := direct_fields edge
      have low := spare_after_charge (l := l) (k := k) 380 lim req (by omega)
      have same : Imported.remaining k = Imported.remaining l := by
        simp only [Imported.remaining,lim,req]
        rfl
      obtain ⟨stored,access,room,cap⟩ := spliced p inside edit p.slots p.reserve.graph
      have grow := spliced_grown edit
      have names := spliced_names edit
      have space := p.reserve.stack
      rw [List.length_cons] at space
      refine ⟨by rw [names,keys]; exact p.targets,⟨by rw [keys]; exact p.registry.keys,cached⟩,
        slots,after,imports,?_,booked,⟨cap.less low,by omega⟩,stored,access,
        room.less (by unfold futureSlots; omega),by rw [names,dir]; exact p.spelling,?_,
        p.inside.trans_le grow.bodies,fun q mem => ?_,?_,by unfold Limited; rw [lim]; exact p.limits⟩
      · exact direct_roots edge fun j x i read root =>
          (p.roots j x i read root).trans_le grow.bodies
      rotate_left
      · rw [put] at mem
        exact (p.owners q mem).later present
      · have few := p.few
        have len : splices.val.length = l.state.splices.val.length + 1 := by
          rw [log,List.length_append,List.length_singleton]
          rfl
        unfold due at few ⊢
        rw [List.length_cons] at few
        rw [put,spl]
        change l.state.deferred.val.length + splices.val.length + (todo.length + spare 380 k) ≤ most
        omega
      intro y mem
      refine (p.waits y (List.mem_cons_of_mem _ mem)).later grow present ?_
      intro r' u' _ _ wait
      refine wait.later keys (keep u') ?_
      intro e seen
      rw [spl] at seen
      change e ∈ splices.val at seen
      rw [log] at seen
      rcases List.mem_append.mp seen with old|new
      · exact .inl old
      right
      rw [List.mem_singleton.mp new]
      intro eq
      obtain ⟨⟨t,_,read,waiting,_⟩,_⟩ := wait
      change u = u' at eq
      rw [←eq] at read
      cases Option.some.inj (entry.2.symm.trans read.2)
      exact Bool.false_ne_true (waiting.symm.trans done)
  cases step with
  | over => exact popped rfl _ _
  | paid _ _ receipt _ edge =>
    obtain ⟨splices,rfl,log⟩ := receipt
    obtain ⟨lim,req,_⟩ := direct_fields edge
    apply popped
    simp only [Imported.remaining,lim,req]
    rfl

private theorem imported (p : Running table body most l g todo) (entry : Recorded l.state u s) :
    ChildrenReady l.state s.imports.val := by
  intro i mem
  rw [p.imports _ _ entry] at mem
  unfold SourceImage.direct at mem
  obtain ⟨e,seen,pick⟩ := List.mem_filterMap.mp mem
  obtain ⟨t,read⟩ := p.shelf.events e seen
  rw [read.2] at pick
  have same : e.unit = i := by
    split at pick
    · dsimp only at pick
      split at pick
      · exact Option.some.inj pick
      cases pick
    cases pick
  rw [←same]
  exact ⟨t,read,p.shelf.closures _ _ read⟩

/-- Two files whose ends are scheduled are different files. -/
private theorem apart {r' : Request} {u' : graph.Unit} {m : Usize}
    (p : Running table body most l g (.Complete r u prior :: todo))
    (mem : .Complete r' u' m ∈ todo) : u' ≠ u := by
  rintro rfl
  obtain ⟨_,_,⟨s,i,read,_,_,key⟩,_⟩ := p.waits _ List.mem_cons_self
  obtain ⟨_,_,⟨s',i',read',_,_,key'⟩,_⟩ := p.waits _ (List.mem_cons_of_mem _ mem)
  cases Option.some.inj (read.2.symm.trans read'.2)
  obtain ⟨_,_,spec⟩ := Ownership.indexed p.targets.table s.url 0#usize
  have same := Option.some.inj (((spec _).mpr key.key).symm.trans ((spec _).mpr key'.key))
  obtain ⟨_,_,once,_⟩ := p.aligned
  have fresh := (List.nodup_cons.mp once).1
  apply fresh
  rw [same]
  exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩

/-- The end of a file joins it. A clean file enters the cache. -/
private theorem Running.closed (p : Running table body most l g (.Complete r u prior :: todo))
    (stack : Stack l.work todo) (n : reports.Reports) :
    ∃ k h, cache.Loader.finish l g n r u prior = .ok (k,h) ∧ Running table body most k h todo ∧
      Stack k.work todo ∧ rank k todo < rank l (.Complete r u prior :: todo) := by
  obtain ⟨owner,reads,⟨s,id,entry,waiting,root,key⟩,first⟩ := p.waits _ List.mem_cons_self
  obtain ⟨_,_,_,marked,free⟩ := p.aligned
  have active := (marked r.target.index).mp List.mem_cons_self
  have vacant := free r.target.index List.mem_cons_self
  obtain ⟨k,h,b,run,receipt,edit,save,work⟩ := entering_finish stack entry root reads.site
    p.booked.room.2 active vacant p.sources (imported p entry) (p.parent owner) n
  have cached := cached_finish p.registry.files entry waiting root key vacant receipt save
  have booked := p.booked.close receipt save
  have slots := source_close_slots p.aligned receipt save
  have imports := p.imports.publication p.shelf.events entry waiting first receipt save
  have inside := p.roots _ _ _ entry root
  obtain ⟨stored,access,room,cap⟩ := spliced p inside edit p.slots p.reserve.graph
  have grow := spliced_grown edit
  have names := spliced_names edit
  obtain ⟨splices,rfl,log⟩ := receipt
  have shelf := (p.shelf.move (q := (cleared l r).state) rfl rfl le_rfl).receipt
    (k := {cleared l r with state := {(cleared l r).state with splices}})
    entry owner ⟨splices,rfl,log⟩
  have facts : k.limits = l.limits ∧ k.state.requests = l.state.requests ∧
      k.targets = l.targets ∧ k.directive = l.directive ∧
      k.state.aggregate = l.state.aggregate ∧ k.state.splices = splices ∧
      k.state.deferred = l.state.deferred ∧ Shelf k.state ∧
      (∀ j, Present l.state j → Present k.state j) ∧
      (∀ j x i, Recorded k.state j x → x.root = some i → i.val < g.bodies.val.length) ∧
      ∀ j ≠ u, ∀ x, Recorded l.state j x → ∃ y, Recorded k.state j y ∧
        y.completed = x.completed ∧ y.root = x.root ∧ y.url = x.url ∧ y.text = x.text := by
    cases save with
    | failed =>
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,shelf,fun _ hit => hit,p.roots,
        fun _ _ x read => ⟨x,read,rfl,rfl,rfl,rfl⟩⟩
    | @saved v weight _ _ closure edge =>
      have closed := shelf.replace (t := completed s v weight) entry closure.recorded
      obtain ⟨after,present⟩ := Shelf.direct (l := publish {cleared l r with
        state := {(cleared l r).state with splices}} r u s v weight) closed edge
      obtain ⟨lim,req,keys,dir,agg,spl,put,keep⟩ := direct_fields edge
      refine ⟨lim,req,keys,dir,agg,spl,put,after,
        fun j hit => present j (present_replace entry _ hit),?_,?_⟩
      · refine direct_roots edge fun j x i read at_ => ?_
        rcases read_after entry (completed s v weight) read with ⟨rfl,rfl⟩|⟨_,old⟩
        · exact p.roots _ _ i entry at_
        exact p.roots j x i old at_
      intro j other x read
      exact keep j x (Imported.other entry read other _)
  obtain ⟨lim,req,keys,dir,agg,spl,put,after,present,roots,keep⟩ := facts
  have same : Imported.remaining k = Imported.remaining l := by
    simp only [Imported.remaining,lim,req]
  have price : spare 380 k = spare 380 l := by
    simp only [spare,same,lim,agg]
  have space := p.reserve.stack
  rw [List.length_cons] at space
  refine ⟨k,h,run,⟨by rw [names,keys]; exact p.targets,⟨by rw [keys]; exact p.registry.keys,cached⟩,
    slots,after,imports,fun j x i read at_ => (roots j x i read at_).trans_le grow.bodies,booked,
    ⟨by rw [price]; exact cap,by rw [price]; omega⟩,stored,access,
    by unfold futureSlots; rw [price,same]; exact room,by rw [names,dir]; exact p.spelling,?_,
    p.inside.trans_le grow.bodies,fun q mem => (p.owners q (by rwa [put] at mem)).later present,?_,
    by unfold Limited; rw [lim]; exact p.limits⟩,work,popped same _ _⟩
  rotate_left
  · have few := p.few
    have len : splices.val.length = l.state.splices.val.length + 1 := by
      rw [log,List.length_append,List.length_singleton]
      rfl
    unfold due at few ⊢
    rw [List.length_cons] at few
    rw [put,spl,price]
    omega
  intro y mem
  refine (p.waits y (List.mem_cons_of_mem _ mem)).later grow present ?_
  intro r' u' m eq wait
  have differ : u' ≠ u := apart p (eq ▸ mem)
  refine wait.later keys (keep u' differ) ?_
  intro e seen
  rw [spl,log] at seen
  rcases List.mem_append.mp seen with old|new
  · exact .inl old
  right
  rw [List.mem_singleton.mp new]
  exact differ.symm

/-- The text of each answer becomes a tree of its own behind the graph. -/
private theorem children (one : OneDocument) {y : Step} (p : Running table body most l g (y :: todo))
    (r : Request) (item : SourceImage.Resource) : ChildrenOf l g r item := by
  intro depth count room nest text response v log s sources saved clean low arena root a left put
  have limit := p.reserve.graph
  have start := p.slots
  rw [← sent_cost count log 380] at limit
  rw [← sent_slots count log] at start
  have slots := (start.append slot_price append_charge limit saved clean put).space
  obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate limit
  have read := saved.parsed
  have same : s.text = text := congrArg modules.source.Source.text saved.entry
  rw [←same] at read
  have fit := Imported.budget (u := Imported.next l) read
    (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
  have access := p.stored.addresses p.access read ready.indexed fit put.appended.1
    put.appended.2.2.1 put.linked slots
  have paths := fresh_paths read ready.indexed fit p.stored.empty put.appended.1 put.fresh
  have single := one _ _ _ _ read clean _ _ _ ready.indexed ready.counted fit p.stored.empty
    put.appended.1 root put.appended.2.2.2 paths
  exact source_marked_region ⟨access.edges,access.safe,single,paths⟩ put.tagged

/-- What a scan of a stored graph returns can be visited later. -/
theorem scanned_reads {key start} {xs : Sites} (edges : Ownership.Edges g)
    (safe : Configured.Absent.Readable g)
    (load : Words.Spells g.names key (.text (RustM2.Encoding.units "load")))
    (scan : modules.discover.sites g key start = .ok xs) : ∀ x ∈ xs.val, Reads g x := by
  intro x hit
  refine ⟨(source_site_reachable edges safe scan x hit).2,?_,?_⟩
  · intro m sel
    obtain ⟨_,_,_,_,_,read,_⟩ := (SiteReads.scan load scan hit).holder m sel
    exact (List.getElem?_eq_some_iff.mp read).choose
  intro w tag
  obtain ⟨a,owner,_,arm,mem,same⟩ := source_discovery_family scan x hit w tag
  rw [←same]
  exact ((edges.entries a owner).2.2.2.2.2 arm mem).1

private theorem unused (space : l.state.sources.val.length < Usize.max) :
    ¬Present l.state (Imported.next l) := by
  rintro ⟨_,_,read⟩
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have := next_val (l := l) space
  omega

/-- A file that is not in the cache is refused, or read and scheduled. -/
private theorem Running.fetched (one : OneDocument)
    (p : Running table body most l g (.Visit r.context r.literal :: todo)) (stack : Stack l.work todo)
    (sel : Selected l g table r.literal r.target word item)
    (empty : l.cached.val[r.target.index.val]? = some none) (n : reports.Reports) :
    ∃ k h out tasks, Loader.fetch l g n table r = .ok (k,h,out) ∧ Running table body most k h tasks ∧
      Stack k.work tasks ∧ rank k tasks < rank l (.Visit r.context r.literal :: todo) := by
  obtain ⟨owner,reads⟩ := p.waits _ List.mem_cons_self
  have ranges := children one p r item
  have enough := p.reserve.fetch_room allocation_rate region_rate ranges
  obtain ⟨k,h,out,ids,tasks,run,step,work⟩ := entering_fetch [] p.sources stack sel.idle
    sel.atIndex reads.holder p.reserve.graph.graph.indexed p.aggregate enough n
  obtain ⟨⟨extra,append,len,fresh⟩,count⟩ := entering_sources step
  obtain ⟨_,_,log,dir,lim,keys,put,_⟩ := fetch_fields step
  have words := fetch_words step
  obtain ⟨shelf,imports⟩ := p.shelf.append p.imports append log fresh count
  obtain ⟨keep,sides⟩ := recorded_append append
  have present : ∀ j, Present l.state j → Present k.state j := fun _ hit => hit.imp (keep _)
  have slots := p.slots.fetch slot_price append_charge p.reserve.graph step
  have reserve := p.reserve.after_fetch allocation_rate region_rate ranges step
  have booked := p.booked.fetch p.reserve allocation_rate region_rate ranges step
  have registry := p.registry.fetch step
    ⟨extra,append,len,fun a mem => ⟨(fresh a mem).1,(fresh a mem).2.1⟩⟩
  have aligned := source_fetch_slots (todo := todo) p.aligned sel.idle empty step
  have issued := issued_stack p.sources step
  suffices facts : Stored h ∧ GraphAccess h ∧ Grown g h ∧
      ∀ y ∈ tasks, Waits table.resources.val k h y by
    obtain ⟨stored,access,grow,waits⟩ := facts
    refine ⟨k,h,out,tasks,run,⟨
      by rw [keys]; exact p.targets.later words reserve.graph.graph.indexed,registry,aligned,shelf,
      imports,?_,booked,reserve,stored,access,slots,by rw [dir]; exact words _ _ p.spelling,waits,
      p.inside.trans_le grow.bodies,
      fun q mem => (p.owners q (by rwa [put] at mem)).later present,by
        unfold due
        rw [put,log]
        exact (Nat.add_le_add_left
          (p.reserve.task_bound allocation_rate region_rate ranges step) _).trans p.few,
      by unfold Limited; rw [lim]; exact p.limits⟩,
      work,step.falls work _⟩
    intro j x i read root
    rcases sides j x read with old|⟨new,_⟩
    · exact (p.roots j x i old root).trans_le grow.bodies
    exact (fresh x new).2.2.2 i root
  have older (grow : Grown g h) : ∀ y ∈ todo, Waits table.resources.val k h y := by
    intro y mem
    refine (p.waits y (List.mem_cons_of_mem _ mem)).later grow present ?_
    intro _ _ _ _ wait
    exact wait.later keys (fun s read => ⟨s,keep _ s read,rfl,rfl,rfl,rfl⟩)
      fun e mem => .inl (by rwa [log] at mem)
  cases issued with
  | unchanged same =>
    have grow : Grown g h := by
      rw [same]
      exact ⟨le_rfl,le_rfl,le_rfl⟩
    refine ⟨?_,?_,grow,older grow⟩
    · rw [same]
      exact ⟨p.stored.empty,p.stored.nested,p.stored.members⟩
    rw [same]
    exact ⟨Unloaded.extended words p.access.edges,Unloaded.readable p.access.safe _⟩
  | @child room text v s sources arena root a left held xs depth count nested event response
      saved clean low put tagged scan record =>
    subst tagged
    have region := ranges depth count room nested text response v event s sources saved clean low
      arena root a left put
    have grow : Grown g (tag arena (Imported.next l) root a) :=
      (preserved_grown put.appended.2.2.1).trans (marked_grown put.tagged)
    have cap := p.reserve.graph
    rw [← sent_cost count event 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    refine ⟨(p.stored.append read ready.indexed fit put.appended.1 put.appended.2.2.1).mark
        put.tagged,⟨region.edges,region.readable⟩,grow,?_⟩
    have visits := scanned_reads region.edges region.readable (words _ _ p.spelling) scan
    intro y mem
    rcases List.mem_append.mp mem with new|old
    · obtain ⟨load,hit,rfl⟩ := List.mem_map.mp new
      exact ⟨.inr ⟨_,record⟩,visits load hit⟩
    rcases List.mem_cons.mp old with rfl|old
    · refine ⟨owner.later present,reads.later grow,⟨_,root,record,?_,rfl,?_⟩,?_⟩
      · change s.completed = false
        rw [saved.entry]
        rfl
      · have url : r.target.url = s.url := by
          rw [saved.entry]
          rfl
        have known := sel.canonical (s := s) p.registry url (by rw [response,same])
        exact ⟨by rw [keys]; exact known.key,known.url,known.reply⟩
      rintro ⟨e,seen,unit⟩
      rw [log] at seen
      exact unused p.sources (unit ▸ p.shelf.events e seen)
    exact older grow y old

/-- The invariant does not read the stack of tasks itself. -/
theorem Running.work (p : Running table body most l g todo) (w : walk.Pending Step) :
    Running table body most {l with work := w} g todo :=
  ⟨p.targets,p.registry.move rfl rfl rfl rfl,p.aligned,p.shelf,p.imports,p.roots,
    ⟨p.booked.count,p.booked.size,p.booked.requests,p.booked.space⟩,
    ⟨p.reserve.graph,p.reserve.stack⟩,p.stored,p.access,p.slots,p.spelling,
    fun y mem => (p.waits y mem).later ⟨le_rfl,le_rfl,le_rfl⟩ (fun _ hit => hit)
      fun _ _ _ _ wait => wait.later rfl (fun s read => ⟨s,read,rfl,rfl,rfl,rfl⟩) fun _ mem => .inl mem,
    p.inside,p.owners,p.few,p.limits⟩

/-- Each step of the second load returns and keeps the invariant. -/
theorem entering_next (one : OneDocument) :
    Imported.Next table fun l g _ todo => Running table body most l g todo := by
  intro l g n x todo p live w pop stack
  replace p := p.work w
  change ∃ k h out tasks, Loader.step {l with work := w} g n table x = .ok (k,h,out) ∧
    Running table body most k h tasks ∧ Stack k.work tasks ∧
      rank k tasks < rank {l with work := w} (x :: todo)
  replace stack : Stack ({l with work := w} : Loader).work todo := stack
  generalize {l with work := w} = l at p stack ⊢
  cases x with
  | Complete r u prior =>
    obtain ⟨k,h,run,next,work,less⟩ := p.closed stack n
    exact ⟨k,h,n,todo,by rw [Loader.step,run,bind_ok]; rfl,next,work,less⟩
  | Visit c x =>
    cases tag : x.branch with
    | some w =>
      obtain ⟨k,h,out,run,next,work,less⟩ := p.deferred tag stack n
      exact ⟨k,h,out,todo,run,next,work,less⟩
    | none =>
      have route : Dispatch l g n table c x := entering_dispatch ⟨p.imports,p.booked.room.2⟩
        p.targets p.aligned.1 p.aligned.2.1 tag
      cases route with
      | refusal call => exact ⟨_,_,_,todo,call,p.refused.1,stack,p.refused.2⟩
      | @fresh t word item sel empty call =>
        obtain ⟨k,h,out,tasks,run,next⟩ :=
          Running.fetched (r := requestAt l c x t) one p stack sel empty n
        exact ⟨k,h,out,tasks,call.trans run,next⟩
      | @reuse t word item u sel hit call =>
        obtain ⟨k,h,out,run,next,work,less⟩ :=
          Running.hit (r := requestAt l c x t) p stack hit n
        exact ⟨k,h,out,todo,call.trans run,next,work,less⟩

/-- What a second load leaves: valid handles and readable dots, members with their owners, an
address for each record, and a finite layout with the clause. -/
structure Landed (g : graph.Graph) (body : graph.Instance) : Prop where
  access : GraphAccess g
  stored : Stored g
  size : Host.Storage.cells g ≤ Usize.max
  layout : ∃ diagram, Structural.Layout g .Loaded diagram ∧ .Body body ∈ diagram.nodes

/-- The graph of the second load is complete in this sense at each step. -/
theorem entering_layout (p : Running table body most l g todo) : Landed g body := by
  obtain ⟨d,_,layout,_,nodes,_⟩ := p.access.edges.profile .Loaded
  have := p.slots.cells
  exact ⟨p.access,p.stored,by omega,d,layout,by
    rw [nodes]
    exact (Host.Storage.within g _).mpr p.inside⟩

/-- A second load that starts in the invariant returns. -/
theorem entering_plan (one : OneDocument) (ready : Running table body most l g tasks) :
    Plan table (fun m h => m.cancelled = false → Landed h body) l g n tasks
      fun l g _ todo => Running table body most l g todo where
  initial w _ := ready.work w
  step := entering_next one
  ordinary _ _ _ state _ := entering_layout state
  interrupted _ _ _ _ _ state _ _ := entering_layout state

end RustM4.Configured.SourceEntering
