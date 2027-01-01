import Proofs.M4.SourceLocatingAloof
import Proofs.M4.SourceParserActions

/-! The parser sets the name after a dot aside. The receiver of a dot and the
targets of an `open` never stand aside. Lowering, splices and the native
definitions keep this. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas.Std katlang_kernel RustM2 Lowering

/-- A stored expression that does not stand aside. -/
def Own (g : graph.Graph) (F : Nat → Prop) (n : graph.Node) : Prop :=
  n.val < g.nodes.val.length ∧ ¬F n.val

/-- No entry of the open row `k` stands aside. -/
private def Opening (g : graph.Graph) (F : Nat → Prop) (k : graph.Rows) : Prop :=
  ∃ v, g.rows.val[k.val]? = some v ∧ ∀ n ∈ v.val, Own g F n

/-- `F` holds the expressions that stand aside for a dot. No receiver and no target is one. -/
structure Away (g : graph.Graph) (F : Nat → Prop) : Prop where
  low : ∀ k, F k → k < g.nodes.val.length
  dots : ∀ e ∈ g.nodes.val, ∀ m k s x f, e.term = .Dot m k s x f → F f.val
  graces : ∀ k e o l r, F k → g.nodes.val[k]? = some e → e.term = .Grace o l r → F o.val
  steps : ∀ e ∈ g.nodes.val, ∀ m k s x f, e.term = .Dot m k s x f → Own g F m
  blank : ∃ v, g.rows.val[0]? = some v ∧ v.val = []
  opens : ∀ b ∈ g.bodies.val, ∃ v, g.rows.val[b.opens.val]? = some v ∧ ∀ n ∈ v.val, Own g F n

variable {g h v : graph.Graph} {F : Nat → Prop} {n : graph.Node}

private theorem Own.later (ok : Own g F n) (le : g.nodes.val.length ≤ h.nodes.val.length) :
    Own h F n := ⟨ok.1.trans_le le,ok.2⟩

private theorem longer {α : Type} {xs ys : List α} (keep : Keeps xs ys) :
    xs.length ≤ ys.length := by
  by_contra less
  have low : ys.length < xs.length := by omega
  have := (List.getElem?_eq_some_iff.mp (keep _ _ (List.getElem?_eq_getElem low))).choose
  omega

private theorem Opening.later {k} (ok : Opening g F k) (nodes : Keeps g.nodes.val h.nodes.val)
    (rows : Keeps g.rows.val h.rows.val) : Opening h F k := by
  obtain ⟨v,read,all⟩ := ok
  exact ⟨v,rows _ _ read,fun n mem => (all n mem).later (longer nodes)⟩

/-- Helper bodies add reads, blocks and calls, and each of them opens an old row. -/
private theorem Away.adds (ok : Away g F) (more : Absent.Additions g h)
    (opens : ∀ b ∈ h.bodies.val, Opening g F b.opens) : Away h F := by
  refine ⟨fun k aside => (ok.low k aside).trans_le more.nodes,fun e mem m k s x f form => ?_,
    fun k e o l r aside read form => ?_,fun e mem m k s x f form => ?_,?_,fun b mem =>
      (opens b mem).later more.preserved more.original⟩
  · rcases more.terms e mem with old | new
    · exact ok.dots e old m k s x f form
    rw [form] at new
    cases new
  · have old := List.getElem?_eq_getElem (ok.low k aside)
    cases Option.some.inj ((more.preserved _ _ old).symm.trans read)
    exact ok.graces k _ o l r aside old form
  · rcases more.terms e mem with old | new
    · exact (ok.steps e old m k s x f form).later more.nodes
    rw [form] at new
    cases new
  obtain ⟨v,read,nil⟩ := ok.blank
  exact ⟨v,more.original _ _ read,nil⟩

/-- Words, flags and a redirected address change no dot and no Grace. -/
private theorem Away.same (ok : Away g F) (nodes : h.nodes = g.nodes) (rows : h.rows = g.rows)
    (opens : ∀ b ∈ h.bodies.val, ∃ a ∈ g.bodies.val, b.opens = a.opens) : Away h F := by
  refine ⟨by rw [nodes]; exact ok.low,by rw [nodes]; exact ok.dots,by rw [nodes]; exact ok.graces,
    fun e mem m k s x f form => ?_,by rw [rows]; exact ok.blank,fun b mem => ?_⟩
  · rw [nodes] at mem
    exact (ok.steps e mem m k s x f form).later (by rw [nodes])
  obtain ⟨a,old,same⟩ := opens b mem
  rw [same]
  have before : Opening g F a.opens := ok.opens a old
  exact before.later (by rw [nodes]; exact .refl _) (by rw [rows]; exact .refl _)

/-- A splice puts a block in the place of a call. -/
private theorem Away.redirect (ok : Away g F) {node : graph.Node} {e : graph.Expression} {id}
    {nodes : alloc.vec.Vec graph.Expression}
    (set : nodes.val = g.nodes.val.set node.val {e with term := .Block id}) :
    Away {g with nodes} F := by
  have size : nodes.val.length = g.nodes.val.length := by rw [set,List.length_set]
  have back : ∀ (k : Nat) (x : graph.Expression), nodes.val[k]? = some x →
      (∀ i, x.term ≠ .Block i) → g.nodes.val[k]? = some x := by
    intro k x read plain
    by_cases same : node.val = k
    · subst same
      rw [set] at read
      have low := (List.getElem?_eq_some_iff.mp read).choose
      rw [List.getElem?_set_self (by simpa using low)] at read
      cases Option.some.inj read
      exact (plain id rfl).elim
    rwa [set,List.getElem?_set_ne same] at read
  refine ⟨fun k aside => by rw [size]; exact ok.low k aside,fun x mem m k s y f form => ?_,
    fun k x o l r aside read form => ?_,fun x mem m k s y f form => ?_,ok.blank,fun b mem => ?_⟩
  · obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    exact ok.dots x (List.mem_of_getElem? (back i x read (by rw [form]; exact nofun))) m k s y f
      form
  · exact ok.graces k x o l r aside (back k x read (by rw [form]; exact nofun)) form
  · obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    exact (ok.steps x (List.mem_of_getElem? (back i x read (by rw [form]; exact nofun))) m k s y f
      form).later (le_of_eq size.symm)
  obtain ⟨v,read,all⟩ := ok.opens b mem
  exact ⟨v,read,fun n hit => (all n hit).later (le_of_eq size.symm)⟩

open SourceScheduledResolution.Aside (Safe)

/-- A new document brings its own set of names that stand aside. -/
private theorem Away.append {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {cap : Usize}
    {profile : reader.Profile} {region} {S : graph.Rows → Prop} (ok : Away g F)
    (prior : SourceLocating.Stock.Kept S g) (read : parser.parse t cap profile = .ok d)
    (fit : Lowering.Budget unit g t d) (nodes : Keeps g.nodes.val h.nodes.val)
    (call : lower.append unit t d g = .ok (region,h)) : ∃ F, Away h F := by
  obtain ⟨R,safe⟩ := SourceScheduledResolution.Aside.parsed read
  have valid := ParserRoom.Extent.indices read
  obtain ⟨a,old,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ :=
    initial_keep prior.words fit.tables fit.slots
  have goes := call
  rw [run] at goes
  obtain ⟨_,pass,done⟩ := returned goes
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Absent.Growth.owners tail (by simp [enumerated]) pass).adds
  have rows := old.rows.trans adds.original
  let n := g.nodes.val.length
  let F' : Nat → Prop := fun k => F k ∨ ∃ j, k = n + j ∧ R j
  -- Each expression of the document has its copy after the old ones.
  have copy : ∀ (j : Nat) x, d.tree.nodes.val[j]? = some x → ∃ y, h.nodes.val[n + j]? = some y ∧
      Image (baseOf unit g) t d a.names x.form y.term := by
    intro j x hit
    obtain ⟨y,at_,image,_⟩ := data.nodes j x hit
    exact ⟨y,adds.preserved _ _ at_,image⟩
  have least : ∀ k, F k → k < n := ok.low
  have apart : ∀ j, ¬R j → ¬F' (n + j) := by
    rintro j free (old | ⟨i,same,aside⟩)
    · have := least _ old
      omega
    obtain rfl : j = i := by omega
    exact free aside
  have keep : ∀ m, Own g F m → Own h F' m := by
    rintro m ⟨low,free⟩
    refine ⟨low.trans_le (longer nodes),?_⟩
    rintro (old | ⟨j,same,_⟩)
    · exact free old
    have : m.val < n := low
    omega
  have stay : ∀ k, Opening g F k → Opening h F' k := by
    rintro k ⟨v,at_,all⟩
    exact ⟨v,rows _ _ at_,fun m mem => keep m (all m mem)⟩
  have shut : Opening h F' 0#usize := by
    obtain ⟨v,at_,nil⟩ := ok.blank
    exact ⟨v,rows _ _ at_,by simp [nil]⟩
  have scopes : ∀ s ∈ d.tree.bodies.val, ∀ k, Edge (baseOf unit g).bundles s.opens k →
      Opening h F' k := by
    intro s mem k edge
    have source := List.getElem?_eq_getElem (valid.rows s mem).1
    obtain ⟨v,at_,pairs⟩ := data.rows _ _ source
    rw [← show k.val = _ from edge] at at_
    refine ⟨v,adds.original _ _ at_,SourceImage.across pairs fun x hit y spot => ?_⟩
    obtain ⟨low,free⟩ := safe.rows _ (List.mem_of_getElem? source) x hit
    have spot : y.val = n + x.val := spot
    obtain ⟨z,found,image⟩ := copy _ _ (List.getElem?_eq_getElem low)
    exact ⟨by rw [spot]; exact (List.getElem?_eq_some_iff.mp found).choose,
      by rw [spot]; exact apart _ free⟩
  have final := SourceLocating.Stock.lowered (S := Opening h F') read
    ⟨prior.words,prior.named,prior.blank,prior.idle,shut,fun b mem => stay _ (ok.opens b mem)⟩
    fit scopes call
  refine ⟨F',?_,?_,?_,?_,?_,final.opened⟩
  · rintro k (old | ⟨j,rfl,aside⟩)
    · exact (List.getElem?_eq_some_iff.mp
        (nodes _ _ (List.getElem?_eq_getElem (least k old)))).choose
    obtain ⟨_,hit,_⟩ := safe.apart j aside
    obtain ⟨_,there,_⟩ := copy _ _ hit
    exact (List.getElem?_eq_some_iff.mp there).choose
  · intro e mem m k s x f form
    rcases adds.terms e mem with old | new
    · obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp old
      have here := adds.preserved _ _ at_
      by_cases low : i < n
      · cases Option.some.inj ((nodes _ _ (List.getElem?_eq_getElem low)).symm.trans here)
        exact .inl (ok.dots _ (List.getElem_mem low) m k s x f form)
      have high := (List.getElem?_eq_some_iff.mp at_).choose
      rw [sizes.nodes] at high
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      have inside : j < d.tree.nodes.val.length := by
        change n + j < n + _ at high
        omega
      obtain ⟨y,found,image⟩ := copy j _ (List.getElem?_eq_getElem inside)
      cases Option.some.inj (found.symm.trans here)
      generalize raw : (d.tree.nodes.val[j]).form = w at image
      rw [form] at image
      cases image with
      | dot _ _ _ back =>
        exact .inr ⟨_,back,(safe.dot (List.getElem?_eq_getElem inside) raw).2⟩
    rw [form] at new
    cases new
  · rintro k e o l r (old | ⟨j,rfl,aside⟩) found form
    · have here := List.getElem?_eq_getElem (least k old)
      cases Option.some.inj ((nodes _ _ here).symm.trans found)
      exact .inl (ok.graces k _ o l r old here form)
    obtain ⟨x,hit,shape⟩ := safe.apart j aside
    obtain ⟨y,there,image⟩ := copy _ _ hit
    cases Option.some.inj (there.symm.trans found)
    rw [form] at image
    rcases shape with ⟨_,raw⟩ | ⟨i,_,_,_,raw,low,_⟩ <;> rw [raw] at image
    · cases image
    cases image with
    | grace next => exact .inr ⟨_,next,low⟩
  · intro e mem m k s x f form
    rcases adds.terms e mem with old | new
    · obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp old
      have here := adds.preserved _ _ at_
      by_cases low : i < n
      · cases Option.some.inj ((nodes _ _ (List.getElem?_eq_getElem low)).symm.trans here)
        exact keep m (ok.steps _ (List.getElem_mem low) m k s x f form)
      have high := (List.getElem?_eq_some_iff.mp at_).choose
      rw [sizes.nodes] at high
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      have inside : j < d.tree.nodes.val.length := by
        change n + j < n + _ at high
        omega
      obtain ⟨y,found,image⟩ := copy j _ (List.getElem?_eq_getElem inside)
      cases Option.some.inj (found.symm.trans here)
      generalize raw : (d.tree.nodes.val[j]).form = w at image
      rw [form] at image
      cases image with
      | @dot a _ _ _ _ _ _ _ next _ _ _ =>
        obtain ⟨below,free⟩ := (safe.dot (List.getElem?_eq_getElem inside) raw).1
        have next : m.val = n + a.val := next
        obtain ⟨_,there,_⟩ := copy _ _ (List.getElem?_eq_getElem below)
        exact ⟨by rw [next]; exact (List.getElem?_eq_some_iff.mp there).choose,
          by rw [next]; exact apart _ free⟩
    rw [form] at new
    cases new
  obtain ⟨v,at_,nil⟩ := ok.blank
  exact ⟨v,rows _ _ at_,nil⟩

open SourceImage SourceImage.Imported SourceAdmission SourceAdmission.SourceBranches
open modules.acquire Configured.Absent SourceLocating.Stock

variable {l k : Loader} {out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource}

/-- The facts that each step of the loader keeps. -/
private structure Held (g : graph.Graph) : Prop where
  kept : Kept (fun _ => True) g
  away : ∃ F, Away g F

/-- A flag or a module of a body changes neither its kind nor its list nor its opens. -/
private theorem mark {id unit} (prior : Held g) (edit : Marked g h id unit) : Held h := by
  obtain ⟨a,bodies,read,rfl,same⟩ := edit
  obtain ⟨prior,F,far⟩ := prior
  refine ⟨⟨prior.words,prior.named,prior.blank,fun b hit kind => ?_,trivial,fun _ _ => trivial⟩,
    F,far.same rfl rfl fun b hit => ?_⟩ <;> change b ∈ bodies.val at hit <;> rw [same] at hit
  · rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact prior.idle b old kind
    have at_ := prior.idle a (List.mem_of_getElem? read)
    cases unit <;> exact at_ kind
  rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact ⟨b,old,rfl⟩
  exact ⟨a,List.mem_of_getElem? read,by cases unit <;> rfl⟩

private theorem splice {node holder id} (prior : Held g)
    (edit : Replacement g h node holder id) : Held h := by
  obtain ⟨prior,F,far⟩ := prior
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    exact ⟨prior.same rfl rfl rfl,F,far.redirect set⟩
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ⟨prior.same rfl rfl rfl,F,far.same rfl rfl fun b hit => ⟨b,hit,rfl⟩⟩

private theorem flags {ps} (prior : Held g) (marks : SourceImage.Flags g ps h) : Held h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (mark prior edit)

private theorem renamed {n : graph.Names} (prior : Held g) (index : Words.Indexed n)
    (old : Words.Embeds g.names n) : Held {g with names := n} := by
  obtain ⟨prior,F,far⟩ := prior
  exact ⟨⟨index,fun ps hit p here => embeds old (prior.named ps hit p here),prior.blank,
    prior.idle,trivial,fun _ _ => trivial⟩,F,far.same rfl rfl fun b hit => ⟨b,hit,rfl⟩⟩

/-- A document enters after the old tables. -/
private theorem entered {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {cap : Usize}
    {profile : reader.Profile} {region} (read : parser.parse t cap profile = .ok d)
    (prior : Held g) (fit : Lowering.Budget unit g t d)
    (stay : Lowering.Keeps g.nodes.val h.nodes.val)
    (call : lower.append unit t d g = .ok (region,h)) : Held h := by
  obtain ⟨prior,F,far⟩ := prior
  exact ⟨lowered read prior fit (fun _ _ _ _ => trivial) call,far.append prior read fit stay call⟩

/-- A step that only adds helper bodies, for every property of their open rows. -/
private theorem grown {n k} (prior : Held g) (more : Absent.Routed g h n k)
    (step : ∀ S, Kept S g → Kept S h) : Held h := by
  obtain ⟨prior,F,far⟩ := prior
  have zero : Opening g F 0#usize := by
    obtain ⟨v,read,nil⟩ := far.blank
    exact ⟨v,read,by simp [nil]⟩
  exact ⟨step _ prior,F,far.adds more.adds (step (Opening g F)
    ⟨prior.words,prior.named,prior.blank,prior.idle,zero,far.opens⟩).opened⟩

private theorem issued {n : reports.Reports} (prior : Held g) (cap : Capacity g (spare 380 l))
    (step : Fetch l g n r item units todo k h out ids tasks) : Held h := by
  cases step with
  | depth | count | nested => exact prior
  | @request _ _ _ _ _ _ v _ count _ log answer =>
    generalize item.response = response at answer
    cases answer with
    | cancelled => exact prior
    | failed done => exact renamed prior done.index done.old
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate | invalid | deep => exact prior
      | @entered s _ _ arena root a left held _ xs saved clean low put =>
        rw [← sent_cost count log 380] at cap
        obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        rw [←same] at read
        have fit := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        exact mark (entered read prior fit put.appended.2.2.1.1 put.appended.1) put.tagged

private theorem after {n : reports.Reports} {x : Step} (prior : Held g)
    (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Held h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact flags prior edits
  | fresh _ _ fetch => exact issued prior before.loaded.state.reserve.graph fetch
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact splice prior edit
  | closed _ _ edit _ => exact splice prior edit

/-- The document of the caller, below the native definitions. -/
private theorem first {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {p : prelude.Prelude} {v : graph.Graph} {cap : Usize} {profile : reader.Profile}
    (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d) : Held v := by
  obtain ⟨index,budget⟩ := root_budget read stage.first
  have none := List.length_eq_zero_iff.mp (ParserRoom.offsets stage.first).nodes
  have shut := List.length_eq_zero_iff.mp (ParserRoom.offsets stage.first).bodies
  refine grown (entered read ?_ budget ?_ stage.appended) (Absent.Growth.install stage.install)
    fun S ok => installed ok stage.install
  · obtain ⟨_,init,_,_,_,_,_,_,table⟩ := Lowering.start
    cases Result.ok_injective (stage.first.symm.trans init)
    have size := (ParserRoom.offsets stage.first).patterns
    refine ⟨⟨index,?_,?_,?_,trivial,fun _ _ => trivial⟩,fun _ => False,nofun,?_,nofun,?_,?_,?_⟩
    · intro v hit p mem
      have blank : v.val ∈ g.patterns.val.map (·.val) := List.mem_map.mpr ⟨_,hit,rfl⟩
      rw [table,List.mem_singleton] at blank
      simp [blank] at mem
    · have low : 0 < g.patterns.val.length := by omega
      have blank : g.patterns.val[0].val ∈ g.patterns.val.map (·.val) :=
        List.mem_map.mpr ⟨_,List.getElem_mem low,rfl⟩
      rw [table,List.mem_singleton] at blank
      exact ⟨_,List.getElem?_eq_getElem low,blank⟩
    · rw [shut]
      simp
    · rw [none]
      simp
    · rw [none]
      simp
    · obtain ⟨w,at_,nil⟩ := (Reserved.empty stage.first).rows
      exact ⟨w,at_,nil⟩
    rw [shut]
    simp
  intro i x hit
  rw [none] at hit
  simp at hit

private theorem journey {n : reports.Reports} (path : Journey 380 o l g n units tasks) :
    Held g := by
  induction path with
  | beginAt start =>
    cases start with
    | start _ _ read _ stage _ _ _ _ _ built _ linked =>
      exact renamed (first stage read) linked.reserve.graph.graph.indexed built.names
  | advance _ before _ _ _ _ _ step _ _ ih => exact after ih (before.work _) step

private theorem slot {i : graph.Instance} {kind} (prior : Held g)
    (call : graph.Graph.slot g kind = .ok (i,h)) : Held h :=
  grown prior (Absent.Growth.fresh call) fun _ ok => slotted ok call

private theorem acquired {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {cap : Usize} {profile : reader.Profile} {policy : budget.Policy} {l : Loaded}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) : Held l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial start budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := indexed stage fit read (ParserRoom.Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,last⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  exact slot (first stage read) last

/-- No receiver and no open target of a loaded program stands aside for a dot. -/
theorem input_away (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : ∃ F, Away l.program F := by
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,run,image,edges,active⟩ := input
  by_cases localOnly : Unloaded.Local l inputs
  · obtain ⟨_,actual,same⟩ := Unloaded.paired read fit run image localOnly
    obtain ⟨prior,F,far⟩ := acquired read (Unloaded.without_resources fit) actual
    have nodes := congrArg graph.Graph.nodes same.other
    have rows := congrArg graph.Graph.rows same.other
    dsimp only at nodes rows
    refine ⟨F,far.same nodes rows fun a hit => ?_⟩
    obtain ⟨b,mem,_,rfl⟩ := same.bodies a hit
    exact ⟨b,mem,rfl⟩
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨clean,_,live⟩ := actions.documents
    have ok := imported_clean fit read run (fun h => localOnly (.inr h))
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,_,last,atEnd⟩ := clean.single.recovery live fit legal read ok stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
    have done := slot (journey path) last
    exact done.away

end RustM4.Configured.SourceAnswering
