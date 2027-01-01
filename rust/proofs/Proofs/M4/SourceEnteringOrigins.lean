import Proofs.M4.RankedScope
import Proofs.M4.SourceEnteringRested
import Proofs.M4.SourceEnteringSeats
import Proofs.M4.SourceReachedSettlementReads
import Proofs.M4.SourceScheduledResolutionOpening
import Proofs.M4.SourceScheduledSettlementEntry

/-! What the scopes know at the end of the first analysis. The first build gives all facts about
levels, sites and parents in the loaded program. Later stages only reset a mark and add empty
slots, and the accepted program keeps every loaded expression in its place. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership Structural SourceScheduledTables
open SourceImage SourceAdmission.SourceBranches Lookup
open SourceScheduledSettlement (Chain Rise Tracked tracked opened entry_ground Under)

/-- The scopes of the first build, read in the loaded program. -/
structure Built (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) : Prop where
  size : s.levels.val.length = g.bodies.val.length
  carried : Carried g s
  above : ∀ i j : graph.Instance, outgoing s.levels.val i = some j → hasParent s j
  outer : hasParent s p.owner
  routes : FixedMiss.Routes g s
  seats : Seats g s
  directive : p.directive.val < g.members.val.length

private theorem paired {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys) :
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro i x read
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨_,rfl,head⟩
    | succ i => exact ih i x read

private theorem Chain.known {last : scope.Scopes} {k : Nat} {i : graph.Instance}
    (h : Chain last.levels.val k i) : hasParent last i := by
  cases h with
  | top read seen _ => exact ⟨_,read,seen⟩
  | up read seen _ _ => exact ⟨_,read,seen⟩

private theorem Rise.known {xs : List (Option scope.Occurrence)} {n : graph.Node} (h : Rise xs n) :
    ∃ r, xs[n.val]? = some (some r) := by
  cases h with
  | top read _ => exact ⟨_,read⟩
  | up read _ _ => exact ⟨_,read⟩

/-- The first build of a program that the schedule accepts. -/
theorem first_build {l : Loaded} (input : Schedule.Input l) :
    ∃ s, scope.build l.program l.prelude l.root = .ok s ∧ Ownership.Tables s ∧
      Completion.ScopeOrigins l.program l.prelude l.root s ∧ Built l.program l.prelude s := by
  have actions := Expansion.ParserJobs.source_parser_actions
  have reads := SourceReachedSettlement.input_reads input
  obtain ⟨a,old,start,first,_⟩ := Schedule.initial_lookup actions input
  have ground := (entry_ground actions input start reads).1
  have native := (SourceScheduledResolution.opening_deep actions input start).2.directive
  obtain ⟨same,_,built⟩ := opened start
  rw [same] at ground native
  refine ⟨a.scopes,built,first.tables,first.owners,?_⟩
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,edges,entered⟩ := input
  obtain ⟨_,direct⟩ := acquired_names run
  obtain ⟨owned,_⟩ := PropertyOwners.acquisition_positions run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,top,kind,_⟩,⟨_,_,group,other,_⟩,_⟩ :=
    Idle.acquired_catalogue image
  have shape : Shape l.program :=
    ⟨(image.reserved read ParserRoom.Meter.parser_storage).rows,direct⟩
  have outside : ∀ b, l.program.bodies.val[l.prelude.owner.val]? = some b ∨
      l.program.bodies.val[l.prelude.math.val]? = some b → b.kind ≠ .Inferred := by
    rintro b (hit | hit)
    · cases Option.some.inj (top.symm.trans hit)
      simp [kind]
    cases Option.some.inj (group.symm.trans hit)
    simp [other]
  have enter : l.root = some i := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,check,_,views⟩ := first_walk read image edges
  cases Result.ok_injective (check.symm.trans entered.2.2)
  obtain ⟨view,form,all,below,_⟩ := views i enter
  have held {x : Part} : x ∈ view.nodes ↔ Host.Storage.InRange l.program x := by
    rw [all]
    exact Host.Storage.within ..
  obtain ⟨last,track,sites,order,flags⟩ := tracked shape outside first.owners form (by
    intro j hit
    cases Option.some.inj (enter.symm.trans hit)
    obtain ⟨_,_,_,stored⟩ := image.position read enter
    exact ⟨held.mpr (List.getElem?_eq_some_iff.mp stored).choose,below.mp rfl⟩)
  have older := fun (i : Nat) l read => paired (List.Forall₂.flip flags) i l read
  have newer : ∀ j, hasParent last j → hasParent a.scopes j := by
    rintro j ⟨x,was,seen⟩
    obtain ⟨y,now,_,ingress,_⟩ := paired flags _ _ was
    exact ⟨y,now,by rw [ingress]; exact seen⟩
  have rises : ∀ (n : graph.Node) r, a.scopes.sites.val[n.val]? = some (some r) →
      Rise last.sites.val n ∧ Under view 300 (.Expr n) := by
    intro n r read
    exact track.sites n r (by rw [← sites]; exact read)
  refine ⟨ground.levels,⟨ground.occurrences,?_,⟨302,fun i low => ground.climb i (ground.levels ▸ low)⟩,
    ground.sites,?_,?_,ground.stored,ground.excluded⟩,?_,newer _ (Chain.known track.outer),
    FixedMiss.Routes.origins owned first.owners,first_seats edges first.owners,native⟩
  · intro x mem free
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨old,was,parent,ingress,_⟩ := older i x read
    rw [parent]
    exact track.idle old (List.mem_of_getElem? was) (ingress.symm.trans free)
  · intro n m r read above
    have rise := (rises n r read).1
    rw [sites] at read
    cases rise with
    | top known free =>
      cases Option.some.inj (Option.some.inj (known.symm.trans read))
      cases free.symm.trans above
    | up known up rest =>
      cases Option.some.inj (Option.some.inj (known.symm.trans read))
      cases Option.some.inj (up.symm.trans above)
      obtain ⟨q,found⟩ := Rise.known rest
      exact ⟨q,by rw [sites]; exact found⟩
  · intro n r read
    exact ((rises n r read).2.tall form (reads.named edges)).weaken (by omega)
  intro i j edge
  unfold outgoing at edge
  obtain ⟨x,read,parent⟩ := Option.bind_eq_some_iff.mp edge
  obtain ⟨old,was,up,ingress,_⟩ := older i.val x read
  rw [up] at parent
  by_cases idle : old.ingress = none
  · cases (track.idle old (List.mem_of_getElem? was) idle).symm.trans parent
  have chain := track.entered i old was idle
  cases chain with
  | top known _ free =>
    cases Option.some.inj (known.symm.trans was)
    cases free.symm.trans parent
  | up known _ above rest =>
    cases Option.some.inj (known.symm.trans was)
    cases Option.some.inj (above.symm.trans parent)
    exact newer _ (Chain.known rest)

private theorem matched {u s : scope.Scopes}
    (levels : u.levels.val.map Settlement.position = s.levels.val.map Settlement.position)
    {i : Nat} {x : scope.Level} (read : u.levels.val[i]? = some x) :
    ∃ y, s.levels.val[i]? = some y ∧ y.parent = x.parent ∧ y.ingress = x.ingress ∧
      y.written = x.written ∧ y.occurrences = x.occurrences := by
  have same := congrArg (fun ls : List scope.Level => ls[i]?) levels
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,get,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have parent := congrArg scope.Level.parent eq
  have ingress := congrArg scope.Level.ingress eq
  have rows := congrArg scope.Level.written eq
  have uses := congrArg scope.Level.occurrences eq
  exact ⟨y,get,parent,ingress,rows,uses⟩

/-- The later stages only reset a mark of each level and add empty slots for sites. -/
private theorem Built.finish {g h : graph.Graph} {p : prelude.Prelude} {s u : scope.Scopes}
    (old : Built g p s)
    (levels : u.levels.val.map Settlement.position = s.levels.val.map Settlement.position)
    (sites : ∃ n, u.sites.val = s.sites.val ++ List.replicate n none)
    (properties : u.properties = s.properties) (excluded : Aligned u.excluded)
    (nodes : g.nodes.val <+: h.nodes.val) (members : h.members = g.members)
    (arms : h.bodies.val.map graph.Algorithm.arms = g.bodies.val.map graph.Algorithm.arms)
    (names : h.names = g.names) (slots : u.sites.val.length ≤ h.nodes.val.length) :
    Built h p u := by
  have bodies : h.bodies.val.length = g.bodies.val.length := by
    simpa using congrArg List.length arms
  have grow : ∀ {n}, SourceScheduledSettlement.Written g n → SourceScheduledSettlement.Written h n :=
    tall_grow (fun i x read => by
      obtain ⟨rest,eq⟩ := nodes
      rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
      exact read) (by rw [names]) (by rw [bodies])
  have kept : ∀ i, hasParent s i → hasParent u i := by
    rintro i ⟨x,read,seen⟩
    obtain ⟨y,get,_,ingress,_⟩ := matched levels.symm read
    exact ⟨y,get,by rw [ingress]; exact seen⟩
  have back : ∀ (n : Nat) r, u.sites.val[n]? = some (some r) → s.sites.val[n]? = some (some r) := by
    intro n r read
    obtain ⟨k,eq⟩ := sites
    rw [eq] at read
    by_cases low : n < s.sites.val.length
    · rwa [List.getElem?_append_left low] at read
    rw [List.getElem?_append_right (by omega)] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  have on : ∀ (n : Nat) r, s.sites.val[n]? = some (some r) → u.sites.val[n]? = some (some r) := by
    intro n r read
    obtain ⟨k,eq⟩ := sites
    rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  have climb : ∀ {k o}, SourceScheduledSettlement.Climb s k o → SourceScheduledSettlement.Climb u k o := by
    intro k o way
    induction way with
    | top => exact .top _
    | up read _ ih =>
      obtain ⟨y,get,parent,_⟩ := matched levels.symm read
      exact .up get (by rw [parent]; exact ih)
  have rise : ∀ {n}, SourceScheduledSettlement.Rising g s n → SourceScheduledSettlement.Rising h u n := by
    intro n way
    induction way with
    | top free => exact .top fun r read => free r (back _ r read)
    | up read above held _ ih => exact .up (on _ _ read) above (grow held) ih
  have size : u.levels.val.length = s.levels.val.length := by
    simpa using congrArg List.length levels
  have carried := old.carried
  refine ⟨by rw [size,old.size,bodies],⟨?_,?_,?_,fun n => rise (carried.sites n),?_,?_,?_,excluded⟩,?_,
    kept _ old.outer,⟨by rw [size,old.size,bodies],?_,?_⟩,⟨slots,?_,?_⟩,
    by rw [members]; exact old.directive⟩
  · intro x mem n hit
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,get,_,_,_,uses⟩ := matched levels read
    exact grow (carried.uses y (List.mem_of_getElem? get) n (by rw [uses]; exact hit))
  · intro x mem free
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,get,parent,ingress,_⟩ := matched levels read
    rw [← parent]
    exact carried.idle y (List.mem_of_getElem? get) (ingress.trans free)
  · obtain ⟨d,all⟩ := carried.climb
    exact ⟨d,fun i low => climb (all i (size ▸ low))⟩
  · intro n m r read above
    obtain ⟨q,found⟩ := carried.recorded n m r (back _ r read) above
    exact ⟨q,on _ q found⟩
  · exact fun n r read => grow (carried.found n r (back _ r read))
  · intro i n m hit
    rw [members]
    exact carried.stored i n m (properties ▸ hit)
  · intro i j edge
    unfold outgoing at edge
    obtain ⟨x,read,parent⟩ := Option.bind_eq_some_iff.mp edge
    obtain ⟨y,get,up,_⟩ := matched levels read
    exact kept j (old.above i j (by simp [outgoing,get,up,parent]))
  · intro x mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,get,_,ingress,_⟩ := matched levels read
    have route := old.routes.entries y (List.mem_of_getElem? get)
    rw [ingress] at route
    unfold FixedMiss.Routed at route ⊢
    rwa [members,bodies]
  · intro n r read
    obtain ⟨low,owner⟩ := old.routes.sites n r (back _ r read)
    exact ⟨low.trans_le nodes.length_le,by rw [bodies]; exact owner⟩
  · intro x mem free
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,get,_,ingress,rows,uses⟩ := matched levels read
    rw [← rows,← uses]
    exact old.seats.blank y (List.mem_of_getElem? get) (ingress.trans free)
  intro x mem f k tag
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨y,get,_,ingress,_⟩ := matched levels read
  obtain ⟨alive,q,b,body,slot⟩ :=
    old.seats.arms y (List.mem_of_getElem? get) f k (ingress.trans tag)
  have same := congrArg (fun xs => xs[f.val]?) arms
  simp only [List.getElem?_map,body,Option.map_some] at same
  obtain ⟨q',found,eq⟩ := Option.map_eq_some_iff.mp same
  exact ⟨kept _ alive,q',b,found,by rw [eq]; exact slot⟩

/-- The completion of the signatures gives each expression one slot. -/
private theorem slotted {l : Loaded} {b : Analysis} {s : scope.Scopes}
    (pass : passes l = .ok b) (ok : RustM3.Projection.Eligible b)
    (build : scope.build l.program l.prelude l.root = .ok s)
    (low : s.sites.val.length ≤ b.program.nodes.val.length) :
    b.scopes.sites.val.length = b.program.nodes.val.length := by
  obtain ⟨_,start,_,_,_,_,result,_,_,_,_,_,again,_,_,_,_,_,_,_,_,scopes,
    _,_,_,_,resolution,_,_,_,_,_,_,_,index,_⟩ := (Applied.join pass ok).route
  cases Result.ok_injective (again.symm.trans build)
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := resolution.stages
  have history := Settlement.tracks settle
  rw [scopes] at history
  rw [completed_sites index,List.length_append,List.length_replicate,history.sites]
  omega

/-- The scopes at the end of the first analysis, for every program with a verdict. -/
theorem final_scopes {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {ops : Slice prelude.Operation} {policy : budget.Policy}
    {inputs : Option modules.source.Inputs} {a : Analysis} {v : admission.Verdict}
    (fit : CallerTables.Fits ops inputs) (legal : ¬Loading.Over t inputs)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) (ready : RustM3.Projection.Eligible a) :
    Built a.program a.prelude a.scopes ∧ Ownership.Tables a.scopes := by
  have read := (Route.entry call legal).1
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_⟩ := Access.source_entry call verdict
  obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
  have document : a.document = b.document := by rw [eq]
  have prelude : a.prelude = l.prelude := by
    rw [eq]
    exact (Route.retains pass).2.2.2.2.1
  rw [document] at read
  have input := passes_input fit legal read (by rw [← document]; exact load) pass ok
  obtain ⟨s,build,tables,origins,built⟩ := first_build input
  obtain ⟨_,_,load',build',line⟩ := Access.lineage call verdict
  cases Result.ok_injective (load'.symm.trans load)
  cases Result.ok_injective (build'.symm.trans build)
  have prior : ∀ b, passes l = .ok b → RustM3.Projection.Eligible b →
      Clauses.CopyWalk.Tables l.program b.program := by
    intro b' pass' yes
    cases Result.ok_injective (pass'.symm.trans pass)
    exact source_request_tables _ _ _ _ _ _ _ _ fit legal read
      (by rw [← document]; exact load) pass yes
  obtain ⟨current,grown⟩ := Clauses.CopyWalk.published_tables call verdict load prior
  obtain ⟨_,_,names,members,properties,indices,excluded,_⟩ := ranked_submission call legal
    (document ▸ read) load ready.2.2.2.2.2.1 build origins tables
  have bodies : a.program.bodies.val.length = l.program.bodies.val.length := by
    simpa using congrArg List.length current.fields
  have arms : a.program.bodies.val.map graph.Algorithm.arms =
      l.program.bodies.val.map graph.Algorithm.arms := by
    have same := congrArg (List.map graph.Algorithm.arms) current.fields
    rw [List.map_map,List.map_map] at same
    exact same
  have slots : a.scopes.sites.val.length ≤ a.program.nodes.val.length := by
    have low := (prior b pass ok).nodes.length_le
    have even := slotted pass ok build (built.seats.slots.trans low)
    have scopes : a.scopes = b.scopes := by rw [eq]
    obtain ⟨_,_,_,_,_,_,_,read',pass',ok',pub',root',_,_,_,check⟩ := Access.source_entry call verdict
    cases Result.ok_injective (read'.symm.trans load)
    cases Result.ok_injective (pass'.symm.trans pass)
    obtain ⟨push,_,_⟩ := Access.admission_gate check
    rw [scopes,even]
    exact List.IsPrefix.length_le ⟨_,push.symm⟩
  rw [prelude]
  refine ⟨built.finish ?_ line.sites properties (excluded built.carried.excluded) grown.nodes members
    arms names slots,indices⟩
  have place := line.placement
  rwa [bodies,built.size,Nat.sub_self,List.replicate_zero,List.append_nil] at place

end RustM4.Configured.SourceEntering
