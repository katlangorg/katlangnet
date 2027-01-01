import Proofs.M4.SourceEnteringSelection
import Proofs.M4.SourceRecordingCarried
import Proofs.M4.SourceRecordingPasses
import Proofs.M4.SourceParserActions
import Proofs.M4.SourceLiveCatalog

/-! An accepted pass only adds rows, chains and expressions behind those of the
loaded program. Detection and rewriting have published frames. Between them the
selection keeps the three tables, and the identification of the declarations
changes none of them. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Access.Root
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open Clauses.CopyWalk SourceRecording

/-- Passes that end well were entered: no check before them failed. -/
theorem passes_entered {t : Slice U16} {profile : reader.Profile}
    {ops : Slice prelude.Operation} {policy : budget.Policy}
    {inputs : Option modules.source.Inputs} {d : raw.Document} {l : Loaded} {a : Analysis}
    (load : acquire t d profile ops policy inputs = .ok l) (pass : passes l = .ok a)
    (yes : Eligible a) : Entered l policy := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,test,_⟩ := (Applied.join pass yes).route
  obtain ⟨_,_,_,_,_,start,run,_,empty,_,_,same,_,_,root⟩ := Access.inspected pass
  cases root (Applied.starting run (Applied.initial_selection empty)
    (same ▸ yes.2.2.2.2.2.1)).2 (Applied.starting run (Applied.initial_selection empty)
    (same ▸ yes.2.2.2.2.2.1)).1.clean
  obtain ⟨trace,clear⟩ := Applied.starting run (Applied.initial_selection empty)
    (same ▸ yes.2.2.2.2.2.1)
  obtain ⟨fine,quiet⟩ := entry_failure start trace.clean
  rw [(Idle.settings load).1] at fine
  exact ⟨fine,quiet,test⟩

/-- An accepted program comes from an input of the schedule. -/
theorem passes_input {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {ops : Slice prelude.Operation} {policy : budget.Policy}
    {inputs : Option modules.source.Inputs} {l : Loaded} {a : Analysis}
    (fit : CallerTables.Fits ops inputs)
    (legal : ¬Loading.Over t inputs) (read : parser.parse t cap profile = .ok a.document)
    (load : acquire t a.document profile ops policy inputs = .ok l) (pass : passes l = .ok a)
    (yes : Eligible a) : Schedule.Input l := by
  obtain ⟨clean,blocked,live⟩ := ParserJobs.source_parser_actions.documents
  obtain ⟨i,root⟩ := Option.isSome_iff_exists.mp
    (ParserRoom.clean_root read (by rw [yes.1]))
  obtain ⟨image,edges⟩ :=
    (Expansion.start clean blocked live).addresses read fit legal (by simp [root]) load
  exact ⟨t,cap,profile,ops,policy,inputs,a.document,i,fit,legal,read,root,load,image,edges,
    passes_entered load pass yes⟩

private theorem prefixed {α : Type} {xs ys : List α}
    (keep : ∀ (i : Nat) v, xs[i]? = some v → ys[i]? = some v) : xs <+: ys :=
  List.prefix_iff_getElem?.mpr fun i low => keep i _ (List.getElem?_eq_getElem low)

private theorem Longer.tables {g h : graph.Graph} (w : Longer g h) : Tables g h :=
  ⟨prefixed fun i v read => w.rows i v not_false read,w.links,w.nodes⟩

private theorem empty_rows {c : signature.Selection} (start : signature.Selection.empty = .ok c) :
    c.system.rows.val = [] := by
  unfold signature.Selection.empty at start
  obtain ⟨_,system,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  unfold signature.System.new at system
  cases Result.ok_injective system
  rfl

/-- An eligible pass only adds rows, chains and expressions behind the loaded ones. -/
theorem source_request_tables : ∀ t cap profile ops policy inputs l b, CallerTables.Fits ops inputs →
    ¬Loading.Over t inputs → parser.parse t cap profile = .ok b.document →
      acquire t b.document profile ops policy inputs = .ok l → passes l = .ok b → Eligible b →
        Tables l.program b.program := by
  intro t cap profile ops policy inputs l b fit legal read load pass yes
  have input := passes_input fit legal read load pass yes
  have actions := ParserJobs.source_parser_actions
  obtain ⟨x,r,_,P⟩ := passed actions input pass yes
  obtain ⟨old,start⟩ := P.start
  obtain ⟨_,_,_,_,_,begun,_,_,empty,_⟩ := Access.inspected pass
  cases Result.ok_injective (start.symm.trans begun)
  have full : r.rewrites.complete = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := P.trace.stages
    rw [eq]
  obtain ⟨_,_,_,m,g,h,_,v,settle,extend,detect,choose,write⟩ :=
    Applied.rewrite_route P.run (Applied.initial_selection empty) full
  obtain ⟨same,_⟩ := SourceScheduledSettlement.opened start
  -- Detection.
  have ground := (SourceScheduledSettlement.entry_ground actions input start
    (SourceReachedSettlement.input_reads input)).1
  have track := (Ownership.Settlement.updates settle).tracks (.refl _)
  have low : ∀ l ∈ r.scopes.levels.val, ∀ n ∈ l.occurrences.val,
      n.val < x.program.nodes.val.length := by
    intro l mem n hit
    have here := List.mem_map_of_mem (f := Ownership.Settlement.position) mem
    rw [track.levels,List.mem_map] at here
    obtain ⟨k,inside,eq⟩ := here
    have equal := congrArg scope.Level.occurrences eq
    change k.occurrences = l.occurrences at equal
    exact (ground.occurrences k inside n (equal ▸ hit)).low
  obtain ⟨⟨v0,at0,empty0⟩,_⟩ := loaded_empty input
  rw [← same] at at0
  have zero : ∀ N g, Longer x.program g → Row (fun _ => False) N Shut g 0#usize :=
    fun N g w => ⟨not_false,v0,w.rows _ _ not_false at0,by rw [empty0]; nofun⟩
  have P0 : Sited (fun _ => False) x.program.nodes.val.length Shut x.program x.map := by
    have blank := SourceScheduledRewriting.blank_map input start
    refine ⟨le_rfl,nofun,nofun,fun i p read => ?_⟩
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    rw [← Result.ok_injective blank] at read
    simp at read
  have one := detected_pass (P0.extend extend) (zero _ _ (.refl _)) low detect
  -- Selection.
  obtain ⟨nodes,rows,links,filled⟩ := selection_same choose (empty_rows empty)
  have mid : Longer g h := ⟨by rw [nodes],by rw [links],fun _ _ _ read => by rwa [rows],by rw [rows]⟩
  -- Rewriting.
  have P1 := one.placed.grow mid.any
  have P2 : Sited (fun _ => False) h.nodes.val.length Shut h m :=
    ⟨le_rfl,nofun,nofun,fun n p read => ⟨nofun,fun late => (P1.outs n p read).2 (P1.size.trans late)⟩⟩
  have two := applied_pass (Q := fun _ => True) P2 (zero _ _ (one.longer.trans mid))
    (fun _ _ => by rw [nodes]; exact filled) (fun _ _ _ => trivial) write
  -- Identification.
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have all := Longer.tables ((one.longer.trans mid).trans two.longer)
  rw [← same]
  exact ⟨slots.2.1 ▸ all.rows,slots.2.2.2 ▸ all.links,slots.1 ▸ all.nodes⟩

end RustM4.Configured.SourceEntering
