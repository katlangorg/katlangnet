import Proofs.M4.SourceEnteringFirst
import Proofs.M4.UnloadedArms

/-! The loaded program and everything that a later load can still add. Each document pays
for its records with its own text, and both loads share one limit for all texts. So the
later load needs less room when the first one was large. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire
open Configured.Absent (Growth)
open Host.Storage (cells)

variable {l k b : Loader} {g h : graph.Graph} {o : Origin} {n out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List Step} {x : Step} {c : Nat}

/-- The stored records and those that the loader can still add. -/
private def Within (c : Nat) (l : Loader) (g : graph.Graph) : Prop := cells g + futureSlots l ≤ c

private theorem marked {id unit} (p : Within c l g) (edit : Marked g h id unit) : Within c l h := by
  obtain ⟨_,_,_,rfl,set⟩ := edit
  simpa only [Within,cells,set,List.length_set] using p

private theorem flagged {ps} (p : Within c l g) (marks : SourceImage.Flags g ps h) :
    Within c l h := by
  induction marks with
  | none => exact p
  | next edit _ ih => exact ih (marked p edit)

private theorem spliced {node holder id} (p : Within c l g)
    (edit : Replacement g h node holder id) : Within c l h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    simpa only [Within,cells,set,List.length_set] using p
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact p

private theorem rejected {q room text s v} (p : Within c l g) (saved : Saved l g q room text s v) :
    Within c (missing (logged l text v)) g := by
  have less := saved_slots saved
  change cells g + futureSlots (logged l text v) ≤ c
  unfold Within at p
  omega

private theorem fetched {q : Request} {item : SourceImage.Resource} (p : Within c l g)
    (cap : Capacity g (spare 380 l))
    (step : Fetch l g n q item units todo k h out ids tasks) : Within c k h := by
  cases step with
  | depth | count | nested => exact p
  | @request width _ _ _ _ _ v depth count fit log answer =>
    have slots := sent_slots count log
    have cost := sent_cost count log 380
    rw [← cost] at cap
    have sent : Within c (sent l v) g := by
      unfold Within at p ⊢
      omega
    have paid := p
    unfold Within at paid
    rw [← slots] at paid
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact sent
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate => exact sent
      | invalid saved | deep saved => exact rejected sent saved
      | @entered s sources out arena root a left held k xs saved clean low put _ _ _ scan eq =>
        have less := saved_slots saved
        obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        have bound := slot_price _ _ _ _ read
        rw [RustM2.deref_val] at bound
        rw [← same] at read
        have fit := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        obtain ⟨delta,_⟩ := append_charge _ _ _ _ _ _ _ read ready.indexed fit put.appended.1
        rw [eq]
        refine marked ?_ put.tagged
        change cells arena + futureSlots (logged (Imported.sent l v) text sources) ≤ c
        omega

private theorem direct {owner u} (step : Direct l k owner u) :
    k.limits = l.limits ∧ k.state.requests = l.state.requests := by
  cases step <;> exact ⟨rfl,rfl⟩

private theorem closed {r : Request} {u s id errors before} (p : Within c l g)
    (receipt : Receipt (cleared l r) b r u false)
    (edit : Replacement g h r.literal.node r.literal.holder id)
    (step : Publication b r u s errors before k) : Within c k h := by
  obtain ⟨_,rfl,_⟩ := receipt
  cases step with
  | failed => exact spliced p edit
  | saved _ _ add =>
    generalize r.context.owner = owner at add
    cases add <;> exact spliced p edit

private theorem after (p : Within c l g) (cap : Capacity g (spare 380 l))
    (step : Effect o l g n units todo x k h out ids tasks) : Within c k h := by
  cases step with
  | refused => exact p
  | deferred tag run =>
    obtain ⟨_,_,marks,_⟩ := flag_write (Loading.postponed tag run)
    obtain ⟨_,rfl⟩ := Loading.pending tag run
    exact flagged p marks
  | fresh _ _ fetch => exact fetched p cap fetch
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact p
    | paid _ amount receipt edit edge =>
      obtain ⟨_,rfl,_⟩ := receipt
      obtain ⟨lim,req⟩ := direct edge
      change k.limits = l.limits at lim
      change k.state.requests = l.state.requests at req
      have low := spare_after_charge 380 lim req (by omega)
      have rest : Imported.remaining k = Imported.remaining l := by
        simp only [Imported.remaining,lim,req]
      have done := spliced p edit
      unfold Within futureSlots at done ⊢
      omega
  | closed _ receipt edit save => exact closed p receipt edit save

private theorem travelled (path : Journey 380 o l g n units tasks) :
    Within (3187900000 + 4 * o.ops.val.length) l g := by
  induction path with
  | beginAt first =>
    cases first with
    | @start t cap empty lowered root a reports prior names xs fit legal read clean stage _
        _ _ _ _ built _ _ w _ =>
      have pay := Imported.balance (t := t) built rfl 380
      have rest : Imported.remaining prior = Imported.requests o.table := by
        simp only [Imported.remaining,Imported.requests,built.amount,built.requests,List.length_nil,
          Nat.sub_zero]
      obtain ⟨index,budget⟩ := root_budget read stage.first
      obtain ⟨delta,_⟩ := append_charge _ _ _ _ _ _ _ read index budget stage.appended
      have origin := ParserRoom.offsets stage.first
      have blank : cells empty = 4 := by
        have levels : empty.levels.val = [] := (PropertyOwners.empty empty stage.first).1
        simp [cells,origin.nodes,origin.rows,origin.patterns,origin.bodies,levels]
      have growth := (Growth.install stage.install).slots
      have price := slot_price _ _ _ _ read
      have short : t.val.length ≤ 2097152 := by
        by_contra long
        obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap o.profile (by omega)
        cases Result.ok_injective (read.symm.trans again)
        omega
      have inside : t.val.length ≤ ceiling o.table := by
        apply le_min _ (by omega)
        exact Nat.le_of_not_gt fun over => legal ⟨o.table,rfl,short,over⟩
      have high : ceiling o.table ≤ 8388608 := Nat.min_le_right _ _
      have small : Imported.requests o.table ≤ 256 := Nat.min_le_right _ _
      have future : futureSlots prior =
          (allowance 380 o.table t + 1 + 5 * Imported.requests o.table : Nat) := by
        rw [futureSlots,pay,rest]
      unfold allowance at future
      change cells o.graph + futureSlots prior ≤ _
      omega
  | @advance l _ _ _ _ _ w _ _ _ _ _ _ before _ _ _ _ _ change _ _ ih =>
    exact after (l := {l with work := w}) ih (before.work w).loaded.state.reserve.graph change

/-- The loaded program and everything that a later load can add to it. -/
theorem first_volume {t cap profile ops policy table d} {l : Loaded}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy (some table) = .ok l) :
    ∀ k : Loader, Limited table k → k.state.aggregate = l.modules.aggregate →
      k.state.requests = l.modules.requests →
        cells l.program + futureSlots k ≤ 3187900001 + 4 * ops.val.length := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,i,b,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨old,_,_,_,same,path,_⟩ := atEnd
  obtain ⟨_,p⟩ := first_running single.single path
  have total := travelled path
  have size : cells l.program = cells b + 1 := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨v,push,slot⟩ := returned slot
    obtain ⟨_,eq⟩ := Prod.mk.inj (Result.ok_injective slot)
    rw [← eq]
    simp only [cells,Host.pushedAny push,List.length_append,List.length_singleton]
    omega
  rw [← same]
  intro k limits used asked
  have equal : futureSlots k = futureSlots old := by
    simp only [futureSlots,spare,Imported.remaining,limits.1,limits.2,p.limits.1,p.limits.2,used,asked]
  change cells b + futureSlots old ≤ 3187900000 + 4 * ops.val.length at total
  omega

end RustM4.Configured.SourceEntering
