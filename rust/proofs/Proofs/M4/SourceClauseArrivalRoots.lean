import Proofs.M4.SourceClauseArrivalStart
import Proofs.M4.SourceRowMount

/-! A module root is never a deconstruction holder, even when it is
reused from the first cache. Track the actual roots at each write of
the source table, including completions. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel SourceEntering SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire
open LoadedRows (Unassigned)

def FreeRoots (m : modules.source.Modules) (g : graph.Graph) : Prop :=
  ∀ u s i, Recorded m u s → s.root = some i → Unassigned g i

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {m : modules.source.Modules} {r : Request} {u : graph.Unit} {s : modules.source.Source}
  {todo tasks : List Step} {id : graph.Instance}

theorem first_roots {t cap profile ops policy table d} {a : Loaded}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy (some table) = .ok a) :
    FreeRoots a.modules a.program := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,i,b,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨old,_,_,_,same,path,walking,_⟩ := atEnd
  rw [← same]
  intro u s j entry root
  have mem := walking.loaded.state.files.rooted _ _ entry (by simp [root])
  obtain ⟨_,_,seen,at_,x,get,clear⟩ := (path.row_tables LoadedRows.mounts).roots u mem
  cases Option.some.inj (entry.2.symm.trans seen.2)
  cases Option.some.inj (root.symm.trans at_)
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
  obtain ⟨v,push,slot⟩ := returned slot
  obtain ⟨_,eq⟩ := Prod.mk.inj (Result.ok_injective slot)
  rw [← eq]
  refine ⟨x,?_,clear⟩
  change v.val[j.val]? = some x
  rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]

theorem FreeRoots.stable (old : FreeRoots m g) (stay : Access.Placement.Stable g h) :
    FreeRoots m h := by
  intro u s i entry root
  obtain ⟨a,read,blank⟩ := old u s i entry root
  have same := congrArg (·[i.val]?) stay.fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨b,spot,eq⟩ := Option.map_eq_some_iff.mp same
  exact ⟨b,spot,(congrArg graph.Algorithm.assignment eq).trans blank⟩

theorem FreeRoots.keep (old : FreeRoots m g) (stay : Preserved g h) :
    FreeRoots m h :=
  fun _ _ _ hit root => (old _ _ _ hit root).preserved stay

theorem FreeRoots.flags {ps} (old : FreeRoots m g) (edit : SourceImage.Flags g ps h) :
    FreeRoots m h := by
  induction edit with
  | none => exact old
  | next step _ ih => exact ih fun _ _ _ hit root => (old _ _ _ hit root).mark step

private theorem FreeRoots.direct {owner} (old : FreeRoots l.state g) (step : Direct l k owner u) :
    FreeRoots k.state g := by
  cases step with
  | top => exact old
  | @edge _ _ a imports entry _ =>
    intro j x i read root
    rcases read_after entry {a with imports} read with ⟨rfl,rfl⟩|⟨_,hit⟩
    · exact old _ _ i entry root
    exact old j x i hit root

private theorem FreeRoots.splice {node holder} (old : FreeRoots m g)
    (edit : Replacement g h node holder id) : FreeRoots m h := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;>
    intro j x i read root <;> obtain ⟨a,get,yes⟩ := old j x i read root <;> exact ⟨a,get,yes⟩

theorem FreeRoots.cached (old : FreeRoots l.state g)
    (step : Reuse l g n r u s id k h out) : FreeRoots k.state h := by
  cases step with
  | over => exact old
  | paid _ _ receipt edit edge =>
    obtain ⟨_,rfl,_⟩ := receipt
    refine FreeRoots.direct ?_ edge
    exact old.splice edit

theorem FreeRoots.closed {b errors before} (old : FreeRoots l.state g)
    (entry : Recorded l.state u s) (receipt : Receipt (cleared l r) b r u false)
    (edit : Replacement g h r.literal.node r.literal.holder id)
    (save : Publication b r u s errors before k) : FreeRoots k.state h := by
  obtain ⟨_,rfl,_⟩ := receipt
  have roots := old.splice edit
  cases save with
  | failed => exact roots
  | @saved v weight _ _ _ edge =>
    refine FreeRoots.direct ?_ edge
    intro j x i read root
    rcases read_after entry (completed s v weight) read with ⟨rfl,rfl⟩|⟨_,hit⟩
    · exact roots _ _ i entry root
    exact roots j x i hit root

private theorem FreeRoots.invalid {text room sources} (old : FreeRoots l.state g)
    (saved : Saved l g r room text s sources) :
    FreeRoots (logged l text sources).state g := by
  intro j x i read root
  have more : (logged l text sources).state.sources.val = l.state.sources.val ++ [s] := saved.table
  rcases (recorded_append more).2 _ _ read with hit | ⟨hit,_⟩
  · exact old _ _ _ hit root
  rw [List.mem_singleton.mp hit,saved.entry] at root
  cases root

theorem FreeRoots.fetch {item units ids} (old : FreeRoots l.state g)
    (cap : Capacity g (spare 380 l))
    (step : Fetch l g n r item units todo k h out ids tasks) : FreeRoots k.state h := by
  cases step with
  | depth | count | nested => exact old
  | @request width _ _ _ _ _ v depth count fit log answer =>
    rw [← sent_cost count log 380] at cap
    have sent : FreeRoots (Imported.sent l v).state g := old
    generalize item.response = response at answer
    cases answer with
    | failed names _ =>
      intro j x i entry root
      obtain ⟨a,get,free⟩ := old j x i entry root
      exact ⟨a,get,free⟩
    | cancelled => exact old
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate => exact old
      | invalid saved _ _ | deep saved _ _ _ _ => exact sent.invalid saved
      | @entered s sources out arena root b left held k xs saved clean low put _ _ _ scan eq =>
        obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        rw [←same] at read
        have budget := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        have clear := (prior% SourceRowMount SourceAdmission.SourceBranches.LoadedRows.root_clear)
          put read clean ready.indexed budget
        rw [eq]
        intro j x i at_ mounted
        have more := (prior% SourceEnteringSteps Configured.SourceEntering.rooted_table) saved root
        rcases (recorded_append more).2 _ _ at_ with hit | ⟨hit,_⟩
        · exact ((old _ _ _ hit mounted).preserved put.appended.2.2.1).mark put.tagged
        rw [List.mem_singleton.mp hit] at mounted
        cases Option.some.inj mounted
        exact clear.mark put.tagged

end RustM4.Configured.SourceClauseArrival
