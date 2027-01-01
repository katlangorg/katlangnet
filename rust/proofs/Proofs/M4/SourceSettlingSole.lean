import Proofs.M4.SourceSettlingRegion
import Proofs.M4.SourceHolderLoad

/-! The holders survive the loader. A tag or a flag changes no edge. A splice
overwrites a call by a reference to the root of a placed unit, which stands on
the right side of no deconstruction. A new document keeps to its own addresses. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel RustM2 Ownership
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step
open Access.Root
open Access.Placement (Holder)
open SourceImage.Discovery (Job Region target)

variable {g h v : graph.Graph} {i j id : graph.Instance} {n node : graph.Node}
  {bodies old new : graph.Instance → Prop} {nodes side first last near far : graph.Node → Prop}
  {up left right : graph.Node → Option Job} {write before later : graph.Instance → Option
      graph.Member}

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

/-- Longer tables keep every holder. -/
private theorem Sole.keep (part : Sole g bodies nodes side up write) (stay : Preserved g h) :
    Sole h bodies nodes side up write := by
  obtain ⟨keepNodes,keepMembers,keepBodies,_,keepRows,_⟩ := id stay
  refine ⟨fun i here => ?_,fun n here => ?_,fun n here => ?_⟩
  · obtain ⟨a,read,stead⟩ := part.body i here
    refine ⟨a,keepBodies _ _ read,?_,?_,stead.family,stead.arms,fun m hit => ?_⟩
    · obtain ⟨v,row,facts⟩ := stead.opens
      exact ⟨v,keepRows _ _ row,facts⟩
    · obtain ⟨v,row,facts⟩ := stead.output
      exact ⟨v,keepRows _ _ row,facts⟩
    obtain ⟨p,member,good,own⟩ := stead.members m hit
    refine ⟨p,keepMembers _ _ member,good,fun held => own ?_⟩
    obtain ⟨b,stored,_⟩ := part.body _ good
    obtain ⟨k,eq⟩ := held
    rw [keepBodies _ _ stored] at eq
    exact ⟨k,by rw [stored]; exact eq⟩
  · obtain ⟨e,xs,read,order,facts⟩ := part.node n here
    exact ⟨e,xs,keepNodes _ _ read,children_kept stay _ order,facts⟩
  obtain ⟨e,read,facts⟩ := part.side n here
  exact ⟨e,keepNodes _ _ read,facts⟩

private theorem Sole.fields (part : Sole g bodies nodes side up write) (same : h.bodies = g.bodies)
    (members : h.members = g.members) (rows : h.rows = g.rows) (links : h.links = g.links)
    (table : h.nodes = g.nodes) : Sole h bodies nodes side up write := by
  have held : ∀ k, Holder h k = Holder g k := fun k => by simp only [Holder,same]
  refine ⟨fun i here => ?_,fun n here => ?_,by rw [table]; exact part.side⟩
  · obtain ⟨a,read,stead⟩ := part.body i here
    exact ⟨a,by rw [same]; exact read,by rw [rows]; exact stead.opens,
      by rw [rows]; exact stead.output,stead.family,stead.arms,
      by simp only [members,held]; exact stead.members⟩
  obtain ⟨e,xs,read,order,facts⟩ := part.node n here
  exact ⟨e,xs,by rw [table]; exact read,by rw [children_same rows links]; exact order,facts⟩

private theorem Sole.mark {unit} (part : Sole g bodies nodes side up write)
    (edit : SourceImage.Marked g h id unit) : Sole h bodies nodes side up write := by
  obtain ⟨a,bs,read,rfl,set⟩ := edit
  have back : ∀ k, Holder {g with bodies := bs} k → Holder g k := by
    intro k held
    unfold Holder at held ⊢
    simp only [set] at held
    by_cases same : id.val = k
    · subst k
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at held
      rw [read]
      cases unit <;> exact held
    rwa [List.getElem?_set_ne same] at held
  refine ⟨fun i here => ?_,fun n here => ?_,part.side⟩
  · obtain ⟨b,at_,stead⟩ := part.body i here
    have each : ∀ m ∈ b.properties.val, ∃ p, g.members.val[m.val]? = some p ∧ bodies p.body ∧
        (Holder {g with bodies := bs} p.body.val → write p.body = some m) := fun m hit => by
      obtain ⟨p,member,good,own⟩ := stead.members m hit
      exact ⟨p,member,good,fun held => own (back _ held)⟩
    change ∃ a, bs.val[i.val]? = some a ∧ _
    rw [set]
    by_cases same : i = id
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
      cases Option.some.inj (read.symm.trans at_)
      refine ⟨_,rfl,?_⟩
      cases unit <;> exact ⟨stead.opens,stead.output,stead.family,stead.arms,each⟩
    rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
    exact ⟨b,at_,stead.opens,stead.output,stead.family,stead.arms,each⟩
  obtain ⟨e,xs,at_,order,facts⟩ := part.node n here
  exact ⟨e,xs,at_,(children_same (g := g) rfl rfl _).trans order,facts⟩

private theorem Sole.flags {ps} (part : Sole g bodies nodes side up write)
    (marks : SourceImage.Flags g ps h) : Sole h bodies nodes side up write := by
  induction marks with
  | none => exact part
  | next edit _ ih => exact ih (part.mark edit)

/-- A splice points to a body that is already inside. -/
private theorem Sole.splice {holder w} (part : Sole g bodies nodes side up write)
    (inside : bodies id) (free : ¬Holder g id.val) (call : Literal g node w)
    (edit : Replacement g h node holder id) : Sole h bodies nodes side up write := by
  cases holder with
  | none =>
    obtain ⟨e,ns,read,rfl,set⟩ := edit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,here,_⟩ := call
    cases Option.some.inj (read.symm.trans here)
    refine ⟨fun i here => ?_,fun n here => ?_,fun n here => ?_⟩
    · obtain ⟨a,at_,stead⟩ := part.body i here
      exact ⟨a,at_,stead.opens,stead.output,stead.family,stead.arms,stead.members⟩
    · obtain ⟨b,xs,at_,order,once,parts,blocks⟩ := part.node n here
      change ∃ e xs, ns.val[n.val]? = some e ∧ _
      rw [set]
      by_cases same : n = node
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
        exact ⟨_,[],rfl,rfl,.nil,by simp,fun i eq => by cases eq; exact inside⟩
      rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
      exact ⟨b,xs,at_,(children_same (g := g) rfl rfl _).trans order,once,parts,blocks⟩
    obtain ⟨b,at_,shape⟩ := part.side n here
    change ∃ e, ns.val[n.val]? = some e ∧ _
    rw [set]
    by_cases same : n = node
    · subst same
      cases Option.some.inj (read.symm.trans at_)
      rcases shape with ⟨_,eq⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
    rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
    exact ⟨b,at_,shape⟩
  | some m =>
    obtain ⟨p,ms,read,rfl,set⟩ := edit
    refine ⟨fun i here => ?_,fun n here => ?_,part.side⟩
    · obtain ⟨a,at_,stead⟩ := part.body i here
      refine ⟨a,at_,stead.opens,stead.output,stead.family,stead.arms,fun k hit => ?_⟩
      obtain ⟨q,member,good,own⟩ := stead.members k hit
      change ∃ p, ms.val[k.val]? = some p ∧ _
      rw [set]
      by_cases same : k = m
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
        exact ⟨_,rfl,inside,fun held => (free held).elim⟩
      rw [List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
      exact ⟨q,member,good,own⟩
    obtain ⟨e,xs,at_,order,facts⟩ := part.node n here
    exact ⟨e,xs,at_,(children_same (g := g) rfl rfl _).trans order,facts⟩

/-- Two parts at separate addresses form one part. -/
private theorem Sole.join (one : Sole h old first near left before)
    (two : Sole h new last far right later)
    {k b : Nat} (low : ∀ n, first n → n.val < k) (high : ∀ n, last n → k ≤ n.val)
    (under : ∀ i, old i → i.val < b) (over : ∀ i, new i → b ≤ i.val) :
    Sole h (fun i => old i ∨ new i) (fun n => first n ∨ last n) (fun n => near n ∨ far n)
      (fun n => if n.val < k then left n else right n)
      (fun i => if i.val < b then before i else later i) := by
  have lower : ∀ n, first n → (if n.val < k then left n else right n) = left n :=
    fun n here => ite_eq_left (low n here)
  have upper : ∀ n, last n → (if n.val < k then left n else right n) = right n :=
    fun n here => ite_eq_right (Nat.not_lt.mpr (high n here))
  refine ⟨fun i here => ?_,fun n here => ?_,fun n here => ?_⟩
  · rcases here with here | here
    · obtain ⟨a,read,⟨v,row,each⟩,⟨w,out,once,free⟩,family,arms,members⟩ := one.body i here
      refine ⟨a,read,⟨v,row,fun n hit => .inl (each n hit)⟩,⟨w,out,once,fun n hit => ?_⟩,family,
        fun kind x hit => .inl (arms kind x hit),fun m hit => ?_⟩
      · obtain ⟨good,housed⟩ := free n hit
        exact ⟨.inl good,(lower n good).trans housed⟩
      obtain ⟨p,member,good,own⟩ := members m hit
      exact ⟨p,member,.inl good,fun held => (ite_eq_left (under _ good)).trans (own held)⟩
    · obtain ⟨a,read,⟨v,row,each⟩,⟨w,out,once,free⟩,family,arms,members⟩ := two.body i here
      refine ⟨a,read,⟨v,row,fun n hit => .inr (each n hit)⟩,⟨w,out,once,fun n hit => ?_⟩,family,
        fun kind x hit => .inr (arms kind x hit),fun m hit => ?_⟩
      · obtain ⟨good,housed⟩ := free n hit
        exact ⟨.inr good,(upper n good).trans housed⟩
      obtain ⟨p,member,good,own⟩ := members m hit
      exact ⟨p,member,.inr good,
        fun held => (ite_eq_right (Nat.not_lt.mpr (over _ good))).trans (own held)⟩
  · rcases here with here | here
    · obtain ⟨e,xs,read,order,once,parts,blocks⟩ := one.node n here
      refine ⟨e,xs,read,order,once,fun x hit => ⟨fun s => .inl ((parts x hit).1 s),fun s => ?_⟩,
        fun i eq => .inl (blocks i eq)⟩
      obtain ⟨good,housed⟩ := (parts x hit).2 s
      exact ⟨.inl good,(lower _ good).trans housed⟩
    · obtain ⟨e,xs,read,order,once,parts,blocks⟩ := two.node n here
      refine ⟨e,xs,read,order,once,fun x hit => ⟨fun s => .inr ((parts x hit).1 s),fun s => ?_⟩,
        fun i eq => .inr (blocks i eq)⟩
      obtain ⟨good,housed⟩ := (parts x hit).2 s
      exact ⟨.inr good,(upper _ good).trans housed⟩
  rcases here with here | here
  · obtain ⟨e,read,shape⟩ := one.side n here
    exact ⟨e,read,shape.imp id fun ⟨o,l,r,eq,hit⟩ => ⟨o,l,r,eq,.inl hit⟩⟩
  obtain ⟨e,read,shape⟩ := two.side n here
  exact ⟨e,read,shape.imp id fun ⟨o,l,r,eq,hit⟩ => ⟨o,l,r,eq,.inr hit⟩⟩

variable {l k : Loader} {o : Origin} {r out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}

/-- The placed documents have holders together, and every root is inside. -/
private def Held (o : Origin) (l : Loader) (g : graph.Graph) (units : List graph.Unit) : Prop :=
  ∃ bodies nodes side up write, Sole g bodies nodes side up write ∧
    (∀ i, o.doc.root = some i → bodies i) ∧
    ∀ u ∈ units, ∃ s i, Recorded l.state u s ∧ s.root = some i ∧ bodies i

private theorem Held.move (prior : Held o l g units) (later : RetainedBy l k x)
    (next : ∀ {bodies nodes side up write}, Sole g bodies nodes side up write →
      Sole h bodies nodes side up write) : Held o k h units := by
  obtain ⟨bodies,nodes,side,up,write,part,root,installed⟩ := prior
  refine ⟨bodies,nodes,side,up,write,next part,root,fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,good⟩

private theorem Held.splice {holder u s w} (prior : Held o l g units) (later : RetainedBy l k x)
    (mem : u ∈ units) (entry : Recorded l.state u s) (known : s.root = some id)
    (free : ¬Holder g id.val) (call : Literal g node w)
    (edit : Replacement g h node holder id) : Held o k h units := by
  obtain ⟨bodies,nodes,side,up,write,part,root,installed⟩ := prior
  obtain ⟨t,i,read,same,good⟩ := installed u mem
  cases Option.some.inj (entry.2.symm.trans read.2)
  cases Option.some.inj (known.symm.trans same)
  refine ⟨bodies,nodes,side,up,write,part.splice good free call edit,root,fun u mem => ?_⟩
  obtain ⟨s,i,entry,known,good⟩ := installed u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,i,read,same.root.trans known,good⟩

private theorem all : SourceScheduledResolution.DocumentShape :=
  SourceScheduledResolution.shape_of_names SourceScheduledResolution.open_names

private theorem issued {q : Request} {item : SourceImage.Resource}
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
    obtain ⟨bodies,nodes,side,up,write,part,root,installed⟩ := moved
    exact ⟨bodies,nodes,side,up,write,part,root,fun u mem =>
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
    obtain ⟨more,far,beside,top,give,fresh,entry,over,high⟩ := region_sole region
      (List.getElem?_eq_some_iff.mp put.atRoot).choose
      (all _ _ _ _ read _ _ _ ready.indexed ready.counted fit blank put.appended.1)
      (family_members ready.indexed fit put.appended.1)
    obtain ⟨bodies,nodes,side,up,write,part,rooted,installed⟩ := prior
    have low : ∀ n, nodes n → n.val < g.nodes.val.length := by
      intro n here
      obtain ⟨_,_,read,_⟩ := part.node n here
      exact (List.getElem?_eq_some_iff.mp read).choose
    have under : ∀ i, bodies i → i.val < g.bodies.val.length := by
      intro i here
      obtain ⟨_,read,_⟩ := part.body i here
      exact (List.getElem?_eq_some_iff.mp read).choose
    have both := (part.keep put.appended.2.2.1).join fresh low high under over
    refine ⟨fun i => bodies i ∨ more i,_,_,_,_,by rw [tagged]; exact both.mark put.tagged,
      fun i eq => .inl (rooted i eq),fun u mem => ?_⟩
    rcases added u mem with old | ⟨rfl,_⟩
    · obtain ⟨s,i,entry,known,good⟩ := installed u old
      obtain ⟨t,read,same⟩ := later.sources u s entry
      exact ⟨t,i,read,same.root.trans known,.inl good⟩
    exact ⟨_,root,record,rfl,.inr entry⟩

private theorem unassigned {u s i} (rows : LoadedRows.Tables l g units)
    (entry : Recorded l.state u s) (found : s.root = some i) (mem : u ∈ units) :
    ¬Holder g i.val := by
  obtain ⟨t,id,hit,known,free⟩ := rows.roots u mem
  cases Option.some.inj (entry.2.symm.trans hit.2)
  cases Option.some.inj (found.symm.trans known)
  obtain ⟨a,get,blank⟩ := free
  simp [Holder,get,blank]

private theorem after (prior : Held o l g units) (blank : containsRows g 0#usize [])
    (rows : LoadedRows.Tables l g units)
    (before : Walking 380 o l g units (x :: todo)) (head : AtHead o l g x)
    (call : Loader.step l g r o.table x = .ok (k,h,out))
    (step : Effect o l g r units todo x k h out ids tasks) : Held o k h ids := by
  have later := step.retained before
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior.move later fun part => part
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.move later fun part => part.flags edits
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits files).2
    refine issued (q := requestAt l c y t) prior blank later (fetch_units fetch)
      before.loaded.state.reserve.graph ?_ (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty
  | @cached c y t word item u s id _ _ _ chosen _ entry root hit =>
    cases hit with
    | over => exact prior.move later fun part => part
    | paid money _ _ edit _ =>
      have mem := files.rooted _ _ entry (by simp [root])
      cases tag : y.branch with
      | some w =>
        obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag call)
        exact prior.move later fun part => part.flags edits
      | none =>
        obtain ⟨reads,_⟩ := head tag t word item chosen
        obtain ⟨key,form,spelling,_⟩ := chosen.written
        exact prior.splice later mem entry root (unassigned rows entry root mem)
          (reads.literal key word form spelling) edit
  | closed frame _ edit _ =>
    have mem := files.rooted _ _ frame.entry (by simp [frame.root])
    obtain ⟨_,_,literal,_⟩ := frame.literal
    exact prior.splice later mem frame.entry frame.root
      (unassigned rows frame.entry frame.root mem) literal edit

/-- The document of the caller is a region of its own. -/
private theorem first_region (one : Expansion.Documents)
    (blocked : Expansion.BlockedDocuments) {t : Slice U16}
    {cap : Usize} {profile : reader.Profile} {d : raw.Document} {ops : Slice prelude.Operation}
    {inputs} {p : prelude.Prelude} {root : raw.Body}
    (read : parser.parse t cap profile = .ok d) (rooted : d.root = some root)
    (fit : CallerTables.Fits ops inputs) (stage : Initial t d ops g h p v) :
    Region g h root ∧ root.val < h.bodies.val.length := by
  let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
  have separate : Discovery.Separated t d := by
    by_cases clean : d.diagnostics.errors.val = 0
    · exact one.single.root _ _ _ _ read clean
    exact blocked.separated read clean
  obtain ⟨links,inside⟩ := Discovery.source_links stage read (Unloaded.without_resources fit) policy
  obtain ⟨_,tab,change⟩ := Absent.before_members stage read
  have members := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _
      stage.appended
  have source := (change.holds (tab.safe (ParserRoom.offsets stage.first)
    (ParserRoom.Extent.indices read))).readable members
  refine ⟨⟨links,source,separate _ rooted _ _ stage.first stage.appended,?_⟩,inside _ rooted⟩
  intro j _
  cases j <;> simp [Discovery.Since,(ParserRoom.offsets stage.first).nodes,
    (ParserRoom.offsets stage.first).bodies]

/-- The document of the caller, below the native definitions. -/
private theorem initial {t : Slice U16} {cap : Usize}
    {profile : reader.Profile} {d : raw.Document} {region} {root : raw.Body}
    (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (part : Region g h root ∧ root.val < h.bodies.val.length) (stay : Preserved h v) :
    ∃ bodies nodes side up write, Sole v bodies nodes side up write ∧ bodies root := by
  obtain ⟨index,budget⟩ := root_budget read first
  obtain ⟨_,again,_,count,_⟩ := Lowering.start
  cases Result.ok_injective (again.symm.trans first)
  obtain ⟨rfl,_⟩ := Lowering.SlotCount.appended call
  obtain ⟨bodies,nodes,side,up,write,homes,here,_⟩ := region_sole part.1 part.2
    (all _ _ _ _ read _ _ _ index count budget (Reserved.empty first).rows call)
    (family_members index budget call)
  exact ⟨bodies,nodes,side,up,write,homes.keep stay,here⟩

private theorem travelled (one : Expansion.Documents) (blocked : Expansion.BlockedDocuments)
    (path : Journey 380 o l g r units tasks) : Held o l g units := by
  induction path with
  | beginAt first =>
    cases first with
    | start fit _ read _ stage _ rooted _ _ _ _ _ _ _ _ =>
      obtain ⟨bodies,nodes,side,up,write,part,here⟩ := initial read stage.first stage.appended
        (first_region one blocked read rooted fit stage) stage.ready.holds
      refine ⟨bodies,nodes,side,up,write,part.fields rfl rfl rfl rfl rfl,fun i eq => ?_,by simp⟩
      cases Option.some.inj (rooted.symm.trans eq)
      exact here
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ head call step _ _ ih =>
    have rows := prev.row_tables LoadedRows.mounts
    exact after (l := {l with work := w}) ih prev.registered.empty ⟨rows.paid,rows.roots⟩
      (before.work _) head call step

private theorem flagged {rs m events} (path : History rs m g h units events)
    (idle : Unloaded.NoUnit m) (part : Sole g bodies nodes side up write) :
    units = [] ∧ Sole h bodies nodes side up write := by
  induction path with
  | base => exact ⟨rfl,part⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.fields rfl rfl rfl rfl rfl⟩
  | pending _ _ edit ih => exact ⟨ih.1,ih.2.mark edit⟩
  | source _ _ entry _ root => simp [idle _ _ entry] at root
  | splice _ mem _ _ ih => simp [ih.1] at mem

private theorem Sole.slot {k} (part : Sole g bodies nodes side up write)
    (call : graph.Graph.slot g k = .ok (i,h)) : Sole h bodies nodes side up write := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine part.keep ⟨fun _ _ h => h,fun _ _ h => h,fun i a read => ?_,fun _ _ h => h,
    fun _ _ h => h,fun _ _ h => h,.refl _,rfl⟩
  change v.val[i]? = some a
  rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

/-- Every expression that the analysis can meet has one holder. -/
theorem input_sole (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : ∃ bodies nodes side up write,
      Sole l.program bodies nodes side up write ∧ ∀ i, l.root = some i → bodies i := by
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
    obtain ⟨bodies,nodes,side,up,write,part,here⟩ := initial read first placed
      (first_region single blocked read root fit stage) stay
    refine ⟨bodies,nodes,side,up,write,(flagged history idle part).2.keep last,fun j eq => ?_⟩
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
    obtain ⟨bodies,nodes,side,up,write,part,here,_⟩ := travelled single blocked path
    exact ⟨bodies,nodes,side,up,write,(part.fields rfl rfl rfl rfl rfl).slot slot,
      fun j eq => here j (named.symm.trans eq)⟩

end RustM4.Configured.SourceSettling
