import Proofs.M4.SourceLocatingAloof
import Proofs.M4.SourceParserActions

/-! The loader lowers only parsed documents, and between them it adds names,
marks bodies and redirects one address. So a loaded program stores only names of
its word table and written places in order, and each of its inferred bodies has
the empty first list. The operand of a Grace that a body opens is no name that
stands aside for a dot. -/

namespace RustM4.Configured.SourceLocating.Stock

open Aeneas.Std katlang_kernel RustM2
open SourceImage SourceImage.Imported SourceAdmission SourceAdmission.SourceBranches
open modules.acquire Configured.Absent

variable {g h : graph.Graph} {l k : Loader} {out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource}

/-- What a loaded program keeps about its parameter lists. -/
structure Sound (g : graph.Graph) : Prop where
  named : ∀ ps ∈ g.patterns.val, Listed g.names.words.val.length ps
  blank : ∃ v, g.patterns.val[0]? = some v ∧ v.val = []
  idle : ∀ a ∈ g.bodies.val, a.kind = .Inferred → a.parameters.val = 0

/-- The facts that each step of the loader keeps. -/
private structure Held (g : graph.Graph) : Prop where
  kept : Kept (fun _ => True) g
  aloof : ∃ F, Aloof g F

private theorem Held.sound (ok : Held g) : Sound g := ⟨ok.kept.named,ok.kept.blank,ok.kept.idle⟩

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
    refine ⟨⟨index,?_,?_,?_,trivial,fun _ _ => trivial⟩,fun _ => False,nofun,?_,nofun,?_,?_⟩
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

private theorem input_held (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : Sound l.program ∧ ∃ F, Aloof l.program F := by
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,run,image,edges,active⟩ := input
  by_cases localOnly : Unloaded.Local l inputs
  · obtain ⟨_,actual,same⟩ := Unloaded.paired read fit run image localOnly
    obtain ⟨prior,F,far⟩ := acquired read (Unloaded.without_resources fit) actual
    have lists := congrArg graph.Graph.patterns same.other
    have nodes := congrArg graph.Graph.nodes same.other
    have rows := congrArg graph.Graph.rows same.other
    dsimp only at lists nodes rows
    refine ⟨⟨?_,by rw [lists]; exact prior.blank,fun a hit kind => ?_⟩,F,
      far.same nodes rows fun a hit => ?_⟩
    · rw [lists]
      exact fun ps hit p here => embeds same.names (prior.named ps hit p here)
    · obtain ⟨b,mem,_,rfl⟩ := same.bodies a hit
      exact prior.idle b mem kind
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
    exact ⟨done.sound,done.aloof⟩

/-- A loaded program stores only names of its word table and written places in order, and each of
its inferred bodies has the empty first list. -/
theorem input_sound (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : Sound l.program := (input_held actions input).1

/-- No body of a loaded program opens a Grace over a name that stands aside for a dot. -/
theorem input_aloof (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : ∃ F, Aloof l.program F := (input_held actions input).2

end RustM4.Configured.SourceLocating.Stock

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches
open Ownership.HeadLists (children)

/-- Every parameter pattern of a loaded program is stored: its name, its nested list and its
written place. -/
theorem source_loaded_patterns {l : Loaded} (input : Schedule.Input l) :
    ∀ ps ∈ l.program.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern l.program p := by
  intro ps mem p hit
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨word,place⟩ := (Stock.input_sound actions input).named ps mem p hit
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
  have nested := (SourceSettling.Order.input_ordered actions input).1 i ps read
  have inner : ∀ j, Patterns.child p = some j → j.val < l.program.patterns.val.length :=
    fun j eq => (nested j (List.mem_filterMap.mpr ⟨p,hit,by rw [eq]; rfl⟩)).1
  refine ⟨?_,place⟩
  cases kind : p.kind <;> rw [kind] at word <;> first
    | exact word
    | exact inner _ (by rw [Patterns.child,kind])

end RustM4.Configured.SourceLocating
