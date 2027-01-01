import Proofs.M4.SourceSettlingOrder
import Proofs.M4.SourceScheduleVolume

/-! A list, all lists after it and all flat lists form a part of the table that
is closed under nesting. Nothing in this part names the first list, so the lists
below it are a tree, and its flat form is at most as long as the whole table. -/

namespace RustM4.Configured.SourceSettling.Order

open Aeneas.Std katlang_kernel RustM2
open SourceImage SourceImage.Imported SourceAdmission SourceAdmission.SourceBranches
open modules.acquire Configured.Absent
open Ownership.HeadLists

variable {g h : graph.Graph} {l k : Loader} {out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource}

private theorem mark {id unit} (prior : Ordered g) (edit : Marked g h id unit) : Ordered h := by
  obtain ⟨_,_,_,rfl,_⟩ := edit
  exact prior.same rfl

private theorem splice {node holder id} (prior : Ordered g)
    (edit : Replacement g h node holder id) : Ordered h := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> exact prior.same rfl

private theorem flags {ps} (prior : Ordered g) (marks : SourceImage.Flags g ps h) :
    Ordered h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (mark prior edit)

private theorem issued (prior : Ordered g) (cap : Capacity g (spare 380 l))
    (step : Issued l g r item k h out todo tasks) : Ordered h := by
  cases step with
  | unchanged same => exact prior.same (by rw [same])
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [tagged]
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    exact mark (lowered read prior ready.indexed fit put.appended.1) put.tagged

private theorem after {n : reports.Reports} {x : Step} (prior : Ordered g)
    (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Ordered h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact flags prior edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    exact issued prior before.loaded.state.reserve.graph (issued_stack room fetch)
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact splice prior edit
  | closed _ _ edit _ => exact splice prior edit

/-- The document of the caller, below the native definitions. -/
private theorem first {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {p : prelude.Prelude} {v : graph.Graph} {cap : Usize} {profile : reader.Profile}
    (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d) : Ordered v := by
  obtain ⟨index,budget⟩ := root_budget read stage.first
  refine installed stage.install (lowered read ?_ index budget stage.appended)
  obtain ⟨_,init,_,_,_,_,_,_,table⟩ := Lowering.start
  cases Result.ok_injective (stage.first.symm.trans init)
  intro i v hit j mem
  have blank : v.val = [] := by
    have mem : v.val ∈ g.patterns.val.map (·.val) :=
      List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,rfl⟩
    rwa [table,List.mem_singleton] at mem
  simp [blank,children] at mem

private theorem journey {n : reports.Reports} (path : Journey 380 o l g n units tasks) :
    Ordered g := by
  induction path with
  | beginAt start =>
    cases start with
    | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ => exact (first stage read).same rfl
  | advance _ before _ _ _ _ _ step _ _ ih => exact after ih (before.work _) step

private theorem acquired {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {cap : Usize} {profile : reader.Profile} {policy : budget.Policy} {l : Loaded}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) : Ordered l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial start budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := indexed stage fit read (ParserRoom.Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,last⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  exact slotted last (first stage read)

/-- The parameter lists of a loaded program are nested in order, and each has one holder. -/
theorem input_ordered (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : Ordered l.program ∧ Forest.Safe l.program := by
  obtain ⟨t,cap,profile,ops,p,inputs,d,i,fit,legal,read,_,run,image,edges,active⟩ := input
  by_cases localOnly : Unloaded.Local l inputs
  · obtain ⟨_,actual,same⟩ := Unloaded.paired read fit run image localOnly
    have plain := Unloaded.without_resources fit
    refine ⟨(acquired read plain actual).same ?_,same.forest (Forest.acquired read plain actual)⟩
    rw [same.other]
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨clean,_,live⟩ := actions.documents
    have ok := imported_clean fit read run (fun h => localOnly (.inr h))
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,_,slot,atEnd⟩ := clean.single.recovery live fit legal read ok stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
    exact ⟨slotted slot (journey path),(Forest.Step.slot slot).keeps path.forest⟩

/-- Every stored list has a flat form, which is at most as long as the whole table. -/
theorem flattened (order : Ordered g) (once : (Forest.edges g).Nodup) {i : Nat} {v}
    (read : g.patterns.val[i]? = some v) :
    ∃ ys, Patterns.Expansion g v.val ys ∧
      ys.length ≤ (g.patterns.val.map fun v => v.val.length).sum := by
  classical
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have at_ : ∀ k w, g.patterns.val[k]? = some w → row g k = w.val := by
    intro k w hit
    simp [row,hit]
  suffices found : ∃ slots, Available g [i] slots ∧ slots.Sublist (slotsOf g) by
    obtain ⟨slots,room,part⟩ := found
    obtain ⟨cost,less,sized⟩ := room.account
    obtain ⟨w,ys,stored,flat,size⟩ := sized i (List.mem_singleton_self i)
    cases Option.some.inj (read.symm.trans stored)
    refine ⟨ys,flat,?_⟩
    have small : Ownership.total (width g) slots ≤ Ownership.total (width g) (slotsOf g) :=
      Ownership.subcost part.subperm (width g)
    rw [all_widths] at small
    have here : Ownership.total cost [i] = cost i := by simp [Ownership.total]
    omega
  by_cases flat : children v.val = []
  · have none : nested g [i] = [] := by simp [nested,at_ i v read,flat]
    refine ⟨[i],⟨by simp [none],by simp [none],by simp,by simpa using low⟩,?_⟩
    exact List.singleton_sublist.mpr (List.mem_range.mpr low)
  let slots := (slotsOf g).filter fun k => decide (i ≤ k ∨ Flat g k)
  have part : slots.Sublist (slotsOf g) := List.filter_sublist
  have both (k : Nat) : k ∈ slots ↔ k < g.patterns.val.length ∧ (i ≤ k ∨ Flat g k) := by
    simp [slots,slotsOf]
  have kid : ∀ j, j ∈ nested g slots → j ∈ slots ∧ j ≠ i := by
    intro j hit
    obtain ⟨k,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨bound,good⟩ := (both k).mp mem
    have stored := List.getElem?_eq_getElem bound
    rw [at_ k _ stored] at here
    have late : i ≤ k := good.resolve_right fun calm => by
      rw [calm _ stored] at here
      cases here
    obtain ⟨inside,next⟩ := order k _ stored j here
    refine ⟨(both j).mpr ⟨inside,next.imp_left (by omega)⟩,?_⟩
    rintro rfl
    rcases next with up|calm
    · omega
    exact flat (calm v read)
  refine ⟨slots,⟨?_,?_,List.nodup_range.filter _,fun k mem => ((both k).mp mem).1⟩,part⟩
  · rw [List.singleton_append,List.nodup_cons]
    refine ⟨fun hit => (kid i hit).2 rfl,(part.flatMap _).nodup ?_⟩
    rw [← Forest.all_edges] at once
    exact once
  intro j hit
  rcases List.mem_cons.mp hit with rfl|more
  · exact (both j).mpr ⟨low,.inl le_rfl⟩
  exact (kid j more).1

end RustM4.Configured.SourceSettling.Order
