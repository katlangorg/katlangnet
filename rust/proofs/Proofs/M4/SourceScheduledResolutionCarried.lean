import Proofs.M4.SourceScheduledResolutionShape
import Proofs.M4.SourceChildAddress
import Proofs.M4.SourceBlockedScan
import Proofs.M4.SourceRegistered
import Proofs.M4.SourceRootSites
import Proofs.M4.SourceReachedSettlementLedger

/-! The homes of open targets survive the loader. A tag or a flag changes no
edge, and a splice only adds an edge to the root of a placed unit. A new
document keeps to its own addresses, so its homes stand beside the earlier
ones. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel RustM2 Ownership
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step
open Access.Root

variable {g h v : graph.Graph} {i j id : graph.Instance} {n node : graph.Node}
  {bodies old new : graph.Instance → Prop} {nodes first last : graph.Node → Prop}
  {home left right : graph.Node → Option graph.Instance}

private theorem children_same (rows : h.rows = g.rows) (links : h.links = g.links)
    (t : graph.Term) : children h t = children g t := by
  cases t
  case Dot _ _ _ args _ => cases args <;> simp [children,rows]
  all_goals simp [children,rows,links]

private theorem children_kept (stay : Preserved g h) (t : graph.Term) {es : List Address}
    (read : children g t = some es) : children h t = some es := by
  have rows := stay.2.2.2.2.1
  have links := stay.2.2.2.1
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ at_,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ at_,rfl⟩
  case Comparison =>
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,links _ _ at_,rfl⟩
  all_goals exact read

/-- Longer tables keep every home. -/
private theorem Homed.keep (part : Homed g bodies nodes home) (stay : Preserved g h) :
    Homed h bodies nodes home := by
  obtain ⟨keepNodes,keepMembers,keepBodies,_,keepRows,_⟩ := id stay
  refine ⟨fun i here => ?_,fun n here => ?_⟩
  · obtain ⟨a,read,stead⟩ := part.body i here
    refine ⟨a,keepBodies _ _ read,?_,?_,stead.arms,fun kind m hit => ?_⟩
    · obtain ⟨v,row,facts⟩ := stead.opens
      exact ⟨v,keepRows _ _ row,facts⟩
    · obtain ⟨v,row,facts⟩ := stead.output
      exact ⟨v,keepRows _ _ row,facts⟩
    obtain ⟨p,member,facts⟩ := stead.members kind m hit
    exact ⟨p,keepMembers _ _ member,facts⟩
  obtain ⟨e,xs,read,order,facts⟩ := part.node n here
  exact ⟨e,xs,keepNodes _ _ read,children_kept stay _ order,facts⟩

private theorem Homed.fields (part : Homed g bodies nodes home) (same : h.bodies = g.bodies)
    (members : h.members = g.members) (rows : h.rows = g.rows) (links : h.links = g.links)
    (table : h.nodes = g.nodes) : Homed h bodies nodes home := by
  refine ⟨fun i here => ?_,fun n here => ?_⟩
  · obtain ⟨a,read,stead⟩ := part.body i here
    exact ⟨a,by rw [same]; exact read,by rw [rows]; exact stead.opens,
      by rw [rows]; exact stead.output,stead.arms,by rw [members]; exact stead.members⟩
  obtain ⟨e,xs,read,order,facts⟩ := part.node n here
  exact ⟨e,xs,by rw [table]; exact read,by rw [children_same rows links]; exact order,facts⟩

private theorem Homed.mark {unit} (part : Homed g bodies nodes home)
    (edit : SourceImage.Marked g h id unit) : Homed h bodies nodes home := by
  obtain ⟨a,bs,read,rfl,set⟩ := edit
  refine ⟨fun i here => ?_,fun n here => ?_⟩
  · obtain ⟨b,at_,stead⟩ := part.body i here
    change ∃ a, bs.val[i.val]? = some a ∧ _
    rw [set]
    by_cases same : i = id
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
      cases Option.some.inj (read.symm.trans at_)
      refine ⟨_,rfl,?_⟩
      cases unit <;> exact ⟨stead.opens,stead.output,stead.arms,stead.members⟩
    rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
    exact ⟨b,at_,stead.opens,stead.output,stead.arms,stead.members⟩
  obtain ⟨e,xs,at_,order,facts⟩ := part.node n here
  exact ⟨e,xs,at_,(children_same (g := g) rfl rfl _).trans order,facts⟩

private theorem Homed.flags {ps} (part : Homed g bodies nodes home)
    (marks : SourceImage.Flags g ps h) : Homed h bodies nodes home := by
  induction marks with
  | none => exact part
  | next edit _ ih => exact ih (part.mark edit)

/-- A splice points to a body that is already inside. -/
private theorem Homed.splice {holder} (part : Homed g bodies nodes home) (inside : bodies id)
    (edit : Replacement g h node holder id) : Homed h bodies nodes home := by
  cases holder with
  | none =>
    obtain ⟨e,ns,read,rfl,set⟩ := edit
    refine ⟨fun i here => ?_,fun n here => ?_⟩
    · obtain ⟨a,at_,stead⟩ := part.body i here
      exact ⟨a,at_,stead.opens,stead.output,stead.arms,stead.members⟩
    obtain ⟨b,xs,at_,order,parts,blocks⟩ := part.node n here
    change ∃ e xs, ns.val[n.val]? = some e ∧ _
    rw [set]
    by_cases same : n = node
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
      exact ⟨_,[],rfl,rfl,by simp,fun i eq => by cases eq; exact inside⟩
    rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
    exact ⟨b,xs,at_,(children_same (g := g) rfl rfl _).trans order,parts,blocks⟩
  | some m =>
    obtain ⟨p,ms,read,rfl,set⟩ := edit
    refine ⟨fun i here => ?_,fun n here => ?_⟩
    · obtain ⟨a,at_,stead⟩ := part.body i here
      refine ⟨a,at_,stead.opens,stead.output,stead.arms,fun kind k hit => ?_⟩
      obtain ⟨q,member,good⟩ := stead.members kind k hit
      change ∃ p, ms.val[k.val]? = some p ∧ _
      rw [set]
      by_cases same : k = m
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
        exact ⟨_,rfl,inside⟩
      rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
      exact ⟨q,member,good⟩
    obtain ⟨e,xs,at_,order,facts⟩ := part.node n here
    exact ⟨e,xs,at_,(children_same (g := g) rfl rfl _).trans order,facts⟩

/-- Two parts at separate addresses form one part. -/
private theorem Homed.join (one : Homed h old first left) (two : Homed h new last right)
    {k : Nat} (low : ∀ n, first n → n.val < k) (high : ∀ n, last n → k ≤ n.val) :
    Homed h (fun i => old i ∨ new i) (fun n => first n ∨ last n)
      (fun n => if n.val < k then left n else right n) := by
  have lower : ∀ n, first n → (if n.val < k then left n else right n) = left n :=
    fun n here => ite_eq_left (low n here)
  have upper : ∀ n, last n → (if n.val < k then left n else right n) = right n :=
    fun n here => ite_eq_right (Nat.not_lt.mpr (high n here))
  refine ⟨fun i here => ?_,fun n here => ?_⟩
  · rcases here with here | here
    · obtain ⟨a,read,⟨v,row,once,none,each⟩,⟨w,out,free⟩,arms,members⟩ := one.body i here
      refine ⟨a,read,⟨v,row,once,none,fun n hit => ?_⟩,⟨w,out,fun n hit => ?_⟩,
        fun kind x hit => .inl (arms kind x hit),fun kind m hit => ?_⟩
      · obtain ⟨good,housed⟩ := each n hit
        exact ⟨.inl good,(lower n good).trans housed⟩
      · obtain ⟨good,housed⟩ := free n hit
        exact ⟨.inl good,(lower n good).trans housed⟩
      obtain ⟨p,member,good⟩ := members kind m hit
      exact ⟨p,member,.inl good⟩
    · obtain ⟨a,read,⟨v,row,once,none,each⟩,⟨w,out,free⟩,arms,members⟩ := two.body i here
      refine ⟨a,read,⟨v,row,once,none,fun n hit => ?_⟩,⟨w,out,fun n hit => ?_⟩,
        fun kind x hit => .inr (arms kind x hit),fun kind m hit => ?_⟩
      · obtain ⟨good,housed⟩ := each n hit
        exact ⟨.inr good,(upper n good).trans housed⟩
      · obtain ⟨good,housed⟩ := free n hit
        exact ⟨.inr good,(upper n good).trans housed⟩
      obtain ⟨p,member,good⟩ := members kind m hit
      exact ⟨p,member,.inr good⟩
  · rcases here with here | here
    · obtain ⟨e,xs,read,order,parts,blocks⟩ := one.node n here
      refine ⟨e,xs,read,order,fun x hit => ?_,fun i eq => .inl (blocks i eq)⟩
      obtain ⟨good,housed⟩ := parts x hit
      exact ⟨.inl good,(lower _ good).trans housed⟩
    · obtain ⟨e,xs,read,order,parts,blocks⟩ := two.node n here
      refine ⟨e,xs,read,order,fun x hit => ?_,fun i eq => .inr (blocks i eq)⟩
      obtain ⟨good,housed⟩ := parts x hit
      exact ⟨.inr good,(upper _ good).trans housed⟩

/-- What the parser and the lowering owe for one document. The new part of the
graph is plain: the stored fallbacks of its dots stand apart from its open
targets, and its clause families write no rows. -/
def DocumentShape : Prop :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d →
    ∀ unit, ∀ g h : graph.Graph, Words.Indexed g.names → Lowering.Counted g →
      Lowering.Budget unit g t d → containsRows g 0#usize [] →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) → Plain g h

variable {l k : Loader} {o : Origin} {r out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}

/-- The placed documents have homes together, and every root is inside. -/
private def Held (o : Origin) (l : Loader) (g : graph.Graph) (units : List graph.Unit) : Prop :=
  ∃ bodies nodes home, Homed g bodies nodes home ∧ (∀ i, o.doc.root = some i → bodies i) ∧
    ∀ u ∈ units, ∃ s i, Recorded l.state u s ∧ s.root = some i ∧ bodies i

private theorem Held.move (prior : Held o l g units) (later : RetainedBy l k x)
    (next : ∀ {bodies nodes home}, Homed g bodies nodes home → Homed h bodies nodes home) :
    Held o k h units := by
  obtain ⟨bodies,nodes,home,part,root,installed⟩ := prior
  refine ⟨bodies,nodes,home,next part,root,fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,good⟩

private theorem Held.splice {holder u s} (prior : Held o l g units) (later : RetainedBy l k x)
    (mem : u ∈ units) (entry : Recorded l.state u s) (known : s.root = some id)
    (edit : Replacement g h node holder id) : Held o k h units := by
  obtain ⟨bodies,nodes,home,part,root,installed⟩ := prior
  obtain ⟨t,i,read,same,good⟩ := installed u mem
  cases Option.some.inj (entry.2.symm.trans read.2)
  cases Option.some.inj (known.symm.trans same)
  refine ⟨bodies,nodes,home,part.splice good edit,root,fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,good⟩

private theorem issued {q : Request} {item : SourceImage.Resource} (all : DocumentShape)
    (prior : Held o l g units) (blank : containsRows g 0#usize [])
    (later : RetainedBy l k (.Visit q.context q.literal))
    (added : ∀ u ∈ ids, u ∈ units ∨ (u = Imported.next l ∧ todo.length < tasks.length))
    (cap : Capacity g (spare 380 l))
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g q item)
    (step : Issued l g q item k h out todo tasks) : Held o k h ids := by
  cases step with
  | unchanged same =>
    have moved : Held o k h units := prior.move later fun part => by
      rw [same]
      exact part.fields rfl rfl rfl rfl rfl
    obtain ⟨bodies,nodes,home,part,root,installed⟩ := moved
    exact ⟨bodies,nodes,home,part,root,fun u mem =>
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
    obtain ⟨more,far,lodge,fresh,entry,high⟩ := region_homes region
      (List.getElem?_eq_some_iff.mp put.atRoot).choose
      (all _ _ _ _ read _ _ _ ready.indexed ready.counted fit blank put.appended.1)
    obtain ⟨bodies,nodes,home,part,rooted,installed⟩ := prior
    have low : ∀ n, nodes n → n.val < g.nodes.val.length := by
      intro n here
      obtain ⟨_,_,read,_⟩ := part.node n here
      exact (List.getElem?_eq_some_iff.mp read).choose
    have both := (part.keep put.appended.2.2.1).join fresh low high
    refine ⟨fun i => bodies i ∨ more i,_,_,by rw [tagged]; exact both.mark put.tagged,
      fun i eq => .inl (rooted i eq),fun u mem => ?_⟩
    rcases added u mem with old | ⟨rfl,_⟩
    · obtain ⟨s,i,entry,known,good⟩ := installed u old
      obtain ⟨t,read,same⟩ := later.sources u s entry
      exact ⟨t,i,read,same.root.trans known,.inl good⟩
    exact ⟨_,root,record,rfl,.inr entry⟩

private theorem after (all : DocumentShape) (prior : Held o l g units)
    (blank : containsRows g 0#usize [])
    (before : Walking 380 o l g units (x :: todo)) (head : AtHead o l g x)
    (call : Loader.step l g r o.table x = .ok (k,h,out))
    (step : Effect o l g r units todo x k h out ids tasks) : Held o k h ids := by
  have later := step.retained before
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior.move later id
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.move later fun part => part.flags edits
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits files).2
    refine issued (q := requestAt l c y t) all prior blank later (fetch_units fetch)
      before.loaded.state.reserve.graph ?_ (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty
  | cached _ _ entry root hit =>
    cases hit with
    | over => exact prior.move later id
    | paid _ _ _ edit _ =>
      exact prior.splice later (files.rooted _ _ entry (by simp [root])) entry root edit
  | closed frame _ edit _ =>
    exact prior.splice later (files.rooted _ _ frame.entry (by simp [frame.root]))
      frame.entry frame.root edit

/-- The document of the caller is a region of its own. -/
private theorem first_region (one : Expansion.Documents)
    (blocked : Expansion.BlockedDocuments) {t : Slice U16}
    {cap : Usize} {profile : reader.Profile} {d : raw.Document} {ops : Slice prelude.Operation}
    {inputs} {p : prelude.Prelude} {root : raw.Body}
    (read : parser.parse t cap profile = .ok d) (rooted : d.root = some root)
    (fit : CallerTables.Fits ops inputs) (stage : Initial t d ops g h p v) :
    Discovery.Region g h root ∧ root.val < h.bodies.val.length := by
  let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
  have separate : Discovery.Separated t d := by
    by_cases clean : d.diagnostics.errors.val = 0
    · exact one.single.root _ _ _ _ read clean
    exact blocked.separated read clean
  obtain ⟨links,inside⟩ := Discovery.source_links stage read (Unloaded.without_resources fit) policy
  obtain ⟨_,tab,change⟩ := Absent.before_members stage read
  have members := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  have source := (change.holds (tab.safe (ParserRoom.offsets stage.first)
    (ParserRoom.Extent.indices read))).readable members
  refine ⟨⟨links,source,separate _ rooted _ _ stage.first stage.appended,?_⟩,inside _ rooted⟩
  intro j _
  cases j <;> simp [Discovery.Since,(ParserRoom.offsets stage.first).nodes,
    (ParserRoom.offsets stage.first).bodies]

/-- The document of the caller, below the native definitions. -/
private theorem initial (all : DocumentShape) {t : Slice U16} {cap : Usize}
    {profile : reader.Profile} {d : raw.Document} {region} {root : raw.Body}
    (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (part : Discovery.Region g h root ∧ root.val < h.bodies.val.length) (stay : Preserved h v) :
    ∃ bodies nodes home, Homed v bodies nodes home ∧ bodies root := by
  obtain ⟨index,budget⟩ := root_budget read first
  obtain ⟨_,again,_,count,_⟩ := Lowering.start
  cases Result.ok_injective (again.symm.trans first)
  obtain ⟨rfl,_⟩ := Lowering.SlotCount.appended call
  obtain ⟨bodies,nodes,home,homes,here,_⟩ := region_homes part.1 part.2
    (all _ _ _ _ read _ _ _ index count budget (Reserved.empty first).rows call)
  exact ⟨bodies,nodes,home,homes.keep stay,here⟩

private theorem travelled (one : Expansion.Documents)
    (blocked : Expansion.BlockedDocuments) (all : DocumentShape)
    (path : Journey 380 o l g r units tasks) : Held o l g units := by
  induction path with
  | beginAt first =>
    cases first with
    | start fit _ read _ stage _ rooted _ _ _ _ _ _ _ _ =>
      obtain ⟨bodies,nodes,home,part,here⟩ := initial all read stage.first stage.appended
        (first_region one blocked read rooted fit stage) stage.ready.holds
      refine ⟨bodies,nodes,home,part.fields rfl rfl rfl rfl rfl,fun i eq => ?_,by simp⟩
      cases Option.some.inj (rooted.symm.trans eq)
      exact here
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ head call step _ _ ih =>
    exact after all (l := {l with work := w}) ih prev.registered.empty (before.work _) head call
      step

private theorem flagged {rs m events} (path : History rs m g h units events)
    (idle : Unloaded.NoUnit m) (part : Homed g bodies nodes home) :
    units = [] ∧ Homed h bodies nodes home := by
  induction path with
  | base => exact ⟨rfl,part⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.fields rfl rfl rfl rfl rfl⟩
  | pending _ _ edit ih => exact ⟨ih.1,ih.2.mark edit⟩
  | source _ _ entry _ root => simp [idle _ _ entry] at root
  | splice _ mem _ _ ih => simp [ih.1] at mem

private theorem Homed.slot {k} (part : Homed g bodies nodes home)
    (call : graph.Graph.slot g k = .ok (i,h)) : Homed h bodies nodes home := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine part.keep ⟨fun _ _ h => h,fun _ _ h => h,fun i a read => ?_,fun _ _ h => h,
    fun _ _ h => h,fun _ _ h => h,.refl _,rfl⟩
  change v.val[i]? = some a
  rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

/-- The program that the analysis starts with has homes for its open targets. -/
theorem input_homed (actions : Expansion.ParserJobs.Actions) (all : DocumentShape) {l : Loaded}
    (input : Schedule.Input l) : ∃ bodies nodes home, Homed l.program bodies nodes home ∧
      ∀ i, l.root = some i → bodies i := by
  obtain ⟨single,blocked,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  obtain ⟨_,_,again,begun,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial begun budget
    (SourceImage.sufficient (allocation_room read) fit)
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,atRoot,_,_,stay,_,history,_,_,_,_,_,_,_,last,_⟩ := image
    cases Result.ok_injective (first.symm.trans stage.first)
    cases (Prod.mk.inj (Result.ok_injective (placed.symm.trans stage.appended))).2
    obtain ⟨bodies,nodes,home,part,here⟩ := initial all read first placed
      (first_region single blocked read root fit stage) stay
    refine ⟨bodies,nodes,home,(flagged history idle part).2.keep last,fun j eq => ?_⟩
    cases Option.some.inj (root.symm.trans (atRoot.symm.trans eq))
    exact here
  have named : l.root = d.root := by
    obtain ⟨_,_,_,_,_,_,_,_,atRoot,_⟩ := image
    exact atRoot
  cases inputs with
  | none => exact (idle (Absent.Bill.no_root image (.inl rfl))).elim
  | some table =>
    have clean := imported_clean fit read run idle
    obtain ⟨_,_,_,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_,_⟩ := atEnd
    obtain ⟨bodies,nodes,home,part,here,_⟩ := travelled single blocked all path
    exact ⟨bodies,nodes,home,(part.fields rfl rfl rfl rfl rfl).slot slot,
      fun j eq => here j (named.symm.trans eq)⟩

/-- Every open target of an ordered body is recorded there. -/
theorem input_opened (actions : Expansion.ParserJobs.Actions) (all : DocumentShape) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    SourceReachedSettlement.Opened a.program a.scopes := by
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  rw [(SourceScheduledSettlement.opened start).1]
  obtain ⟨bodies,nodes,home,part,here⟩ := input_homed actions all input
  obtain ⟨_,_,_,_,_,_,_,i,_,_,_,root,_,image,_⟩ := input
  obtain ⟨_,_,_,_,_,_,_,_,atRoot,_⟩ := image
  have at_ := atRoot.trans root
  have owners := first.owners
  rw [at_] at owners
  exact homed_opens part (here i at_) owners

end RustM4.Configured.SourceScheduledResolution
