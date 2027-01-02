import Proofs.M4.SourceParserActions
import Proofs.M4.SourceRestartCapacity
import Proofs.M4.SourceSettlingWalk
import Proofs.M4.SourceSettlingRows

/-! The name table of a loaded program keeps a free slot. A module table adds one name for each
resource and alias, whether its modules are fetched or a source error stops the loader. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open RustM3.Projection Loading
open SourceSettling (begin_fields detected_under)
open SourceScheduledResolution (NarrowRoom FallbackRoom)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers}
  {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

/-- A loader that fetches nothing adds only the names of its table. -/
private theorem quiet_words {g h : graph.Graph} {r p out} {settings : modules.acquire.Settings}
    {table : modules.source.Inputs} {notes} {s : modules.source.Modules}
    (zero : Ownership.containsRows g 0#usize []) (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + Resources.count table.resources.val ≤ Usize.max)
    (why : settings.blocked = true)
    (run : modules.acquire.load g r p settings (some table) notes = .ok (s,h,out)) :
    h.names.words.val.length ≤ g.names.words.val.length + Resources.count table.resources.val := by
  obtain ⟨l,n,start,built⟩ := Resources.start (g := g) settings table valid room
  obtain ⟨cold,empty,_,_,_⟩ := Loading.initial start
  simp only [modules.acquire.load,start,bind_ok,uncurry_apply_pair] at run
  cases r with
  | none =>
    cases Result.ok_injective run
    exact built.words
  | some i =>
    obtain ⟨v,disc,run⟩ := returned run
    obtain ⟨⟨u,_,_⟩,call,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨xs,get,stack,same⟩ := discovered empty disc
    have prior : v.state = l.state := by rw [same]
    have frozen : Cold v := by rw [same]; exact cold
    have skip : v.state.syntax_blocked = true ∨ Deferred xs.val := by
      rw [prior,built.blocked]
      exact .inl why
    have writable := NoLoads.writable (g := {g with names := n}) zero get
    obtain ⟨_,_,_,flags,_⟩ := quiet_walk frozen (by rw [prior,built.cancelled]) stack skip writable call
    rw [flags.fields.1]
    exact built.words

/-- The slot for the recovery leaves the names alone. -/
private theorem slot_names {u v : graph.Graph} {i : graph.Instance} {x : graph.Definition}
    (run : graph.Graph.slot u x = .ok (i,v)) : v.names = u.names := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  exact (congrArg (fun q : graph.Instance × graph.Graph => q.2.names) (Result.ok_injective run)).symm

/-- The name table of a loaded program has a free slot. -/
theorem source_loaded_words (input : Schedule.Input l) : l.program.names.words.val.length < Usize.max := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,_,call,_⟩ := input
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  have small := allocation_room read
  obtain ⟨_,_,v,stage⟩ := SourceImage.initial first budget (SourceImage.sufficient small fit)
  by_cases clean : d.diagnostics.errors.val = 0
  · obtain ⟨_,_,b,slot,last⟩ := single.single.recovery live fit legal read clean stage call
    rw [slot_names slot]
    cases inputs with
    | none =>
      change b = v at last
      rw [last]
      exact stage.ready.room.space.words
    | some table =>
      dsimp only at last
      obtain ⟨old,_,_,_,_,path,_⟩ := last
      have room : b.names.words.val.length +
          (spare 380 old + Resources.count table.resources.val) ≤ Usize.max :=
        path.second_index.graph.space.words
      unfold spare at room
      omega
  · cases inputs with
    | none =>
      obtain ⟨safe,limit⟩ := Absent.indexed stage fit read (ParserRoom.Extent.indices read)
      obtain ⟨_,_,actual,_,_,_,_,slot⟩ := Absent.loaded stage safe limit profile policy
      cases Result.ok_injective (actual.symm.trans call)
      rw [slot_names slot]
      exact stage.ready.room.space.words
    | some table =>
      have wide : Nat.add (Lowering.allocationCount d)
          (358 + Allocation.cost ops.val + (Resources.count table.resources.val+1)) + 1 ≤ Usize.max := by
        have same : Resources.count table.resources.val = (CallerTables.resources (some table)).length +
            ((CallerTables.resources (some table)).map (·.aliases.val.length)).sum := rfl
        simp only [CallerTables.Fits] at fit
        rw [same]
        unfold Allocation.cost
        simp only [Nat.add_eq]
        omega
      obtain ⟨_,_,v',stage,extra⟩ := initial_more first budget wide
      have room : v'.names.words.val.length + (Resources.count table.resources.val + 1) ≤ Usize.max :=
        extra.room.space.words
      obtain ⟨prop,found⟩ := Configured.directive stage.catalogue
      simp only [acquire,stage.first,stage.appended,stage.root,stage.install,bind_ok,uncurry_apply_pair] at call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      simp only [found,diagnostics.Notices.blocked,bind_ok] at call
      obtain ⟨⟨_,b,_⟩,walk,call⟩ := returned call
      have cold := quiet_words stage.reserved.rows stage.ready.room.indexed (by omega) (run := walk) (by
        have bad : d.diagnostics.errors ≠ 0#usize := fun eq => clean (by rw [eq]; rfl)
        simp [bad])
      simp only [uncurry_apply_pair] at call
      obtain ⟨⟨_,u⟩,slot,call⟩ := returned call
      simp only [uncurry_apply_pair] at call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      change u.names.words.val.length < _
      rw [slot_names slot]
      omega

/-- The detected program has a free name slot, too. -/
theorem source_detected_words (narrow : NarrowRoom) (few : FallbackRoom) (state : Schedule.Mapped l a s f k m g t)
    (clean : m.failure = none) : g.names.words.val.length < Usize.max := by
  obtain ⟨_,start⟩ := state.start
  rw [(detected_under narrow few state clean).stable.names,(begin_fields start).1]
  exact source_loaded_words state.input

end RustM4.Configured.SourceReplaying
