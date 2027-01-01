import Proofs.M4.SourceScheduledResolutionAsideReached
import Proofs.M4.SourceRecoveredSpace
import Proofs.M4.SourceParserActions
import Proofs.M4.SourceRegistered
import Proofs.M4.Unfetched

/-! A loaded program is the first document with the native definitions, changed
by a few kinds of steps: a name is added, a body gets a flag or a module, a call
gives way to a module, a parsed document is appended, and at the end one body is
reserved. A property that each of these steps keeps holds for every loaded
program, also for one that was refused or that never asked for a module. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step

/-- A property of programs that each step of the loader keeps. -/
structure Lasting (P : graph.Graph → Prop) : Prop where
  started : ∀ {t cap profile ops g h p v d}, parser.parse t cap profile = .ok d →
    Initial t d ops g h p v → P v
  renamed : ∀ {g : graph.Graph} (names : graph.Names), P g → P {g with names}
  marked : ∀ {g h id unit}, P g → Marked g h id unit → P h
  spliced : ∀ {g h : graph.Graph} {node holder id word}, P g → Literal g node word →
    Replacement g h node holder id → P h
  lowered : ∀ {t cap profile unit} {g h : graph.Graph} {d}, parser.parse t cap profile = .ok d →
    P g → Registered g → Words.Indexed g.names → Lowering.Budget unit g t d →
    lower.append unit t d g = .ok (Lowering.baseOf unit g,h) → P h
  slotted : ∀ {g h : graph.Graph} {i}, P g → graph.Graph.slot g .Inferred = .ok (i,h) → P h

namespace Lasting

variable {P : graph.Graph → Prop} {g h : graph.Graph} {l k : Loader} {o : Origin}
  {r out : reports.Reports} {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step}
  {x : modules.acquire.Step}

private theorem flags {ps} (keep : Lasting P) (old : P g) (marks : SourceImage.Flags g ps h) :
    P h := by
  induction marks with
  | none => exact old
  | next edit _ ih => exact ih (keep.marked old edit)

/-- A request appends at most one parsed document. -/
private theorem fetched {q : Request} {item : SourceImage.Resource} (keep : Lasting P) (old : P g)
    (form : Registered g) (cap : Capacity g (spare 380 l))
    (step : Fetch l g r q item units todo k h out ids tasks) : P h := by
  cases step with
  | depth | count | nested => exact old
  | @request width _ _ _ _ _ v depth count fit log answer =>
    have cost := sent_cost count log 380
    rw [← cost] at cap
    generalize item.response = response at answer
    cases answer with
    | failed => exact keep.renamed _ old
    | cancelled => exact old
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate | invalid | deep => exact old
      | @entered s sources out arena root a left held k xs saved clean low put _ _ _ scan eq =>
        obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        rw [←same] at read
        have fit := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        exact keep.marked (keep.lowered read old form ready.indexed fit put.appended.1) put.tagged

private theorem after (keep : Lasting P) (old : P g) (form : Registered g)
    (reads : SiteReads g (SourceAdmission.SourceBranches.directive x))
    (cap : Capacity g (spare 380 l))
    (step : Effect o l g r units todo x k h out ids tasks) : P h := by
  cases step with
  | refused => exact old
  | deferred tag run =>
    obtain ⟨_,_,marks,_⟩ := flag_write (Loading.postponed tag run)
    exact keep.flags old marks
  | fresh _ _ fetch => exact keep.fetched old form cap fetch
  | cached sel _ _ _ hit =>
    obtain ⟨key,form,spell,_⟩ := sel.written
    cases hit with
    | over => exact old
    | paid _ _ _ edit _ => exact keep.spliced old (reads.literal key _ form spell) edit
  | closed frame _ edit _ =>
    obtain ⟨_,_,call,_⟩ := frame.literal
    exact keep.spliced old call edit

private theorem travelled (keep : Lasting P) (path : Journey 380 o l g r units tasks) : P g := by
  induction path with
  | beginAt first =>
    cases first with
    | start _ _ read _ stage => exact keep.renamed _ (keep.started read stage)
  | @advance l _ _ _ _ _ w _ _ _ _ _ path before _ _ _ head _ change _ _ ih =>
    exact keep.after (l := {l with work := w}) ih path.registered
      (physical_sites 380 _ _ _ _ _ _ path _ (List.mem_cons_self ..)).now
      (before.work w).loaded.state.reserve.graph change

/-- Without a source the loader only adds names and flags. -/
private theorem idled {rs m units events} (keep : Lasting P) (path : History rs m g h units events)
    (idle : Unloaded.NoUnit m) (old : P g) : units = [] ∧ P h := by
  induction path with
  | base => exact ⟨rfl,old⟩
  | words _ _ ih => exact ⟨ih.1,keep.renamed _ ih.2⟩
  | pending _ _ edit ih => exact ⟨ih.1,keep.marked ih.2 edit⟩
  | source _ _ entry _ root => simp [idle _ _ entry] at root
  | splice _ mem _ _ ih => simp [ih.1] at mem

/-- Without a table the loader only reports the directives that it finds. -/
private theorem ungranted {t d profile ops policy l g h p v} (stage : Initial t d ops g h p v)
    (call : acquire t d profile ops policy none = .ok l) :
    ∃ i, graph.Graph.slot v .Inferred = .ok (i,l.program) := by
  simp only [katlang_kernel.acquire,stage.first,stage.appended,stage.root,stage.install,
    diagnostics.Notices.blocked,bind_ok,uncurry_apply_pair] at call
  iterate 5 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,b,_⟩,walk,call⟩ := returned call
  obtain ⟨⟨i,_⟩,slot,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at walk
  obtain ⟨⟨_,_⟩,_,walk⟩ := returned walk
  obtain ⟨_,rest⟩ := Prod.mk.inj (Result.ok_injective walk)
  obtain ⟨rfl,_⟩ := Prod.mk.inj rest
  exact ⟨i,slot⟩

theorem loaded (keep : Lasting P) {t cap profile ops policy inputs d l}
    (fit : CallerTables.Fits ops inputs) (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d)
    (call : acquire t d profile ops policy inputs = .ok l) : P l.program := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases inputs with
  | none =>
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,slot⟩ := ungranted stage call
    exact keep.slotted (keep.started read stage) slot
  | some table =>
    by_cases clean : d.diagnostics.errors.val = 0
    · obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
        (SourceImage.sufficient (allocation_room read) fit)
      obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
      obtain ⟨_,_,_,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage call
      dsimp only at atEnd
      obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
      exact keep.slotted (keep.travelled path) slot
    obtain ⟨_,_,_,stage,extra⟩ := initial_more (left := Resources.count table.resources.val)
      (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
    obtain ⟨image,_,blank,_⟩ := stage.skipped (extra.room.space.restrict (Nat.le_succ _)).words
      (.inl fun eq => clean (by rw [eq]; rfl)) call
    obtain ⟨_,_,_,_,_,begun,placed,_,_,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    cases Result.ok_injective (begun.symm.trans stage.first)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (placed.symm.trans stage.appended))
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (native.symm.trans stage.install))
    have idle : Unloaded.NoUnit l.modules := by
      intro unit source found
      simp [SourceImage.Recorded,blank] at found
    exact keep.slotted (keep.idled history idle (keep.started read stage)).2 slot

end Lasting

end RustM4.Configured.SourceEntering
