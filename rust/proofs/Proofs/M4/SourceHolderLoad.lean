import Proofs.M4.SourceHolderEdits
import Proofs.M4.SourceRowMount

/-! A loader transition can replace a block or member with a reference
to an imported root. The root is unassigned at installation and remains
so on the whole active path, including intervening cache hits. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire
open Configured.Absent SourceImage.Discovery

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step} {root : Option graph.Instance}

namespace Placement

def Appends : Prop :=
  ∀ {g h unit t d cap profile},
    parser.parse t cap profile = .ok d →
    Words.Indexed (graph.Graph.names g) → Lowering.Budget unit g t d →
    lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
    Sources g h d.tree (Lowering.baseOf unit g) ∧
    Origins g h d.tree (Lowering.baseOf unit g) ∧ Generated g h d.tree

theorem Sites.lowered {unit t d cap profile} (built : Appends)
    (prior : Sites g) (stay : Earlier g h)
    (read : parser.parse t cap profile = .ok d) (index : Words.Indexed g.names)
    (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Sites h := by
  obtain ⟨sources,origins,later⟩ := built read index fit call
  exact prior.append (d := d) (unit := unit) stay (ParserRoom.Shells.links read).1
    (fun _ _ free edge => source_free_holder index fit call free edge) later sources origins

theorem Located.names (prior : Located g root) (names : graph.Names) :
    Located {g with names} root :=
  ⟨⟨prior.sites.authors,prior.sites.arms,prior.sites.blocks⟩,prior.entry⟩

private theorem issued (built : Appends) (prior : Located g root)
    (sound : Wiring.Sound g) (edges : Ownership.Edges g) (cap : Capacity g (spare 380 l))
    (step : Issued l g r item k h out todo tasks) : Located h root := by
  cases step with
  | unchanged same =>
    rw [same]
    exact prior.names _
  | @child room text v s sources arena id a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [tagged]
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    have sit := prior.sites.lowered built (.from_edges sound edges put.appended.2.2.1)
      read ready.indexed fit put.appended.1
    refine Located.mark ⟨sit,?_⟩ put.tagged
    intro j eq
    obtain ⟨low,free⟩ := prior.entry j eq
    obtain ⟨bound,sameH⟩ := earlier_body put.appended.2.2.1.2.2.1 low
    exact ⟨bound,fun hold => free (sameH.mp hold)⟩

private theorem unassigned {u s i} (rows : LoadedRows.Tables l g units)
    (entry : Recorded l.state u s) (found : s.root = some i) (mem : u ∈ units) :
    ¬Access.Placement.Holder g i.val := by
  obtain ⟨t,id,hit,known,free⟩ := rows.roots u mem
  cases Option.some.inj (entry.2.symm.trans hit.2)
  cases Option.some.inj (found.symm.trans known)
  obtain ⟨a,get,blank⟩ := free
  simp [Access.Placement.Holder,get,blank]

theorem after (built : Appends) (prior : Located g root) (rows : LoadedRows.Tables l g units)
    (sound : Wiring.Sound g) (edges : Ownership.Edges g)
    (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Located h root := by
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.flags edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits files).2
    exact issued built prior sound edges before.loaded.state.reserve.graph (issued_stack room fetch)
  | cached _ _ entry get hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ =>
      exact prior.splice (unassigned rows entry get (files.rooted _ _ entry (by simp [get]))) edit
  | closed frame _ edit _ =>
    exact prior.splice (unassigned rows frame.entry frame.root
      (files.rooted _ _ frame.entry (by simp [frame.root]))) edit

end Placement

theorem Journey.located (path : Journey 380 o l g n units tasks) (built : Placement.Appends)
    (initial : Placement.Located o.graph o.doc.root) : Placement.Located g o.doc.root := by
  induction path with
  | beginAt first =>
    cases first
    exact initial.names _
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ _ _ step _ _ ih =>
    have rows := prev.row_tables LoadedRows.mounts
    have atWork : LoadedRows.Tables {l with work := w} g units := ⟨rows.paid,rows.roots⟩
    exact Placement.after built ih atWork prev.registered.sound prev.access.edges
      (before.work w) step

end RustM4.SourceAdmission.SourceBranches
