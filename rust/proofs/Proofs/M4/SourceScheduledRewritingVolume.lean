import Proofs.M4.SourceScheduledRewritingState
import Proofs.M4.SourceSlotSteps
import Proofs.M4.SourceDocumentLoad

/-! The size of a loaded program. Each document pays for its table entries
with its own text, and all texts together are limited. So a loaded program
leaves room for the entries that the overlay passes add. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas.Std katlang_kernel Lowering RustM2
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open Configured.Absent (Growth appended_arrays)
open Host.Storage (cells)
open modules.acquire hiding Step

variable {g h v : graph.Graph} {l k b : Loader} {o : Origin} {r out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}
  {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

private theorem price (read : parser.parse t cap profile = .ok d) :
    additions d.tree ≤ 380 * min t.val.length 2097152 + 301 ∧
      d.tree.links.val.length ≤ 380 * min t.val.length 2097152 + 296 := by
  have decl := ParserRoom.Blocks.declarations read
  have arms := Configured.Absent.arm_count read
  have names := Configured.Absent.targets read
  have cost := ParserRoom.Meter.document_footprint read
  unfold ParserRoom.Targets.declarations at decl
  unfold ParserRoom.Registry.assigned ParserRoom.Registry.published at arms
  unfold ParserRoom.Targets.assigned ParserRoom.Targets.written at names
  unfold ParserRoom.Meter.footprint ParserRoom.Meter.cells ParserRoom.TablesUsed at cost
  unfold additions Configured.Absent.laterSlots
  omega

/-- The entries of the caller's document and of the native definitions. -/
private theorem first_stock {ops p region} (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (native : prelude.install h ops = .ok (p,v)) :
    cells v ≤ additions d.tree + 4 * ops.val.length + 204 ∧
      v.links.val.length = d.tree.links.val.length := by
  obtain ⟨index,budget⟩ := root_budget read first
  obtain ⟨rfl,_⟩ := Lowering.SlotCount.appended call
  obtain ⟨delta,_⟩ := append_charge _ _ _ _ _ _ _ read index budget call
  obtain ⟨_,_,_,exactly,pairs⟩ := appended_arrays index budget.tables call
  have origin := ParserRoom.offsets first
  have bodies : g.bodies.val = [] := List.length_eq_zero_iff.mp origin.bodies
  have blank : cells g = 4 := by
    have levels : g.levels.val = [] := (PropertyOwners.empty g first).1
    simp [cells,origin.nodes,origin.rows,origin.patterns,bodies,levels]
  have growth := Growth.install native
  refine ⟨by have := growth.slots; omega,?_⟩
  rw [growth.links,exactly,List.length_eq_zero_iff.mp origin.links,List.nil_append,pairs.length_eq]

/-- What is stored, together with what the rest of the texts can still add. -/
private structure Stock (o : Origin) (l : Loader) (g : graph.Graph) : Prop where
  slots : cells g + futureSlots l ≤ 3187900000 + 4 * o.ops.val.length
  links : 4 * (g.links.val.length + spare 380 l) ≤ 3 * Usize.max

private theorem Stock.move (p : Stock o l g) (size : cells h = cells g) (links : h.links = g.links)
    (one : futureSlots k ≤ futureSlots l) (two : spare 380 k ≤ spare 380 l) : Stock o k h :=
  ⟨by have := p.slots; omega,by rw [links]; have := p.links; omega⟩

private theorem Stock.mark {id unit} (p : Stock o l g) (edit : Marked g h id unit) :
    Stock o l h := by
  obtain ⟨_,_,_,rfl,set⟩ := edit
  exact p.move (by simp only [cells,set,List.length_set]) rfl le_rfl le_rfl

private theorem Stock.flags {ps} (p : Stock o l g) (marks : SourceImage.Flags g ps h) :
    Stock o l h := by
  induction marks with
  | none => exact p
  | next edit _ ih => exact ih (p.mark edit)

private theorem Stock.splice {node holder id} (p : Stock o l g)
    (edit : Replacement g h node holder id) : Stock o l h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    exact p.move (by simp only [cells,set,List.length_set]) rfl le_rfl le_rfl
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact p.move rfl rfl le_rfl le_rfl

private theorem rejected {q room text s v} (p : Stock o l g) (saved : Saved l g q room text s v) :
    Stock o (missing (logged l text v)) g := by
  have a := saved_slots saved
  have b := saved.cost 380
  have one := p.slots
  have two := p.links
  have last : Stock o (logged l text v) g := ⟨by omega,by omega⟩
  exact ⟨last.slots,last.links⟩

private theorem fetched {q : Request} {item : SourceImage.Resource} (p : Stock o l g)
    (cap : Capacity g (spare 380 l))
    (step : Fetch l g r q item units todo k h out ids tasks) : Stock o k h := by
  cases step with
  | depth | count | nested => exact ⟨p.slots,p.links⟩
  | @request width _ _ _ _ _ v depth count fit log answer =>
    have slots := sent_slots count log
    have cost := sent_cost count log 380
    rw [← cost] at cap
    have sent : Stock o (sent l v) g := p.move rfl rfl (by omega) (by omega)
    have one := p.slots
    have two := p.links
    rw [← slots] at one
    rw [← cost] at two
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact ⟨sent.slots,sent.links⟩
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate => exact ⟨sent.slots,sent.links⟩
      | invalid saved | deep saved => exact rejected sent saved
      | @entered s sources out arena root a left held k xs saved clean low put _ _ _ scan eq =>
        have a := saved_slots saved
        have b := saved.cost 380
        obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        have bound := price read
        rw [RustM2.deref_val] at bound
        rw [←same] at read
        have fit := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        obtain ⟨delta,_⟩ := append_charge _ _ _ _ _ _ _ read ready.indexed fit put.appended.1
        obtain ⟨_,_,_,exactly,pairs⟩ := appended_arrays ready.indexed fit.tables put.appended.1
        have least := Nat.min_le_left text.val.length 2097152
        have done : Stock o (logged (Imported.sent l v) text sources) arena := by
          refine ⟨by omega,?_⟩
          rw [exactly,List.length_append,← pairs.length_eq]
          omega
        rw [eq]
        have last := done.mark put.tagged
        exact ⟨last.slots,last.links⟩

private theorem direct {owner u} (step : Direct l k owner u) :
    k.limits = l.limits ∧ k.state.requests = l.state.requests := by
  cases step <;> exact ⟨rfl,rfl⟩

private theorem closed {r : Request} {u s id errors before} (p : Stock o l g)
    (receipt : Receipt (cleared l r) b r u false)
    (edit : Replacement g h r.literal.node r.literal.holder id)
    (step : Publication b r u s errors before k) : Stock o k h := by
  obtain ⟨_,rfl,_⟩ := receipt
  have done := p.splice edit
  cases step with
  | failed => exact ⟨done.slots,done.links⟩
  | saved _ _ add =>
    generalize r.context.owner = owner at add
    cases add <;> exact ⟨done.slots,done.links⟩

private theorem after (p : Stock o l g) (cap : Capacity g (spare 380 l))
    (step : Effect o l g r units todo x k h out ids tasks) : Stock o k h := by
  cases step with
  | refused => exact ⟨p.slots,p.links⟩
  | deferred tag run =>
    obtain ⟨_,_,marks,_⟩ := flag_write (Loading.postponed tag run)
    obtain ⟨_,rfl⟩ := Loading.pending tag run
    have last := p.flags marks
    exact ⟨last.slots,last.links⟩
  | fresh _ _ fetch => exact fetched p cap fetch
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact ⟨p.slots,p.links⟩
    | paid _ amount receipt edit edge =>
      obtain ⟨_,rfl,_⟩ := receipt
      obtain ⟨lim,req⟩ := direct edge
      change k.limits = l.limits at lim
      change k.state.requests = l.state.requests at req
      have low := spare_after_charge 380 lim req (by omega)
      have rest : Imported.remaining k = Imported.remaining l := by
        simp only [Imported.remaining,lim,req]
      exact (p.splice edit).move rfl rfl (by unfold futureSlots; omega) low
  | closed _ receipt edit save => exact closed p receipt edit save

private theorem travelled (path : Journey 380 o l g r units tasks) : Stock o l g := by
  induction path with
  | beginAt first =>
    cases first with
    | @start t cap empty lowered root a reports prior names xs fit legal read clean stage _
        _ _ _ _ built _ _ w _ =>
      have pay := Imported.balance (t := t) built rfl 380
      have rest : Imported.remaining prior = Imported.requests o.table := by
        simp only [Imported.remaining,Imported.requests,built.amount,built.requests,List.length_nil,
          Nat.sub_zero]
      obtain ⟨size,links⟩ := first_stock read stage.first stage.appended stage.install
      obtain ⟨one,two⟩ := price read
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
      have large := RustM3.Driver.platform
      have future : futureSlots prior =
          (allowance 380 o.table t + 1 + 5 * Imported.requests o.table : Nat) := by
        rw [futureSlots,pay,rest]
      unfold allowance at pay future
      constructor
      · change cells o.graph + futureSlots prior ≤ _
        omega
      · change 4 * (o.graph.links.val.length + spare 380 prior) ≤ _
        omega
  | @advance l _ _ _ _ _ w _ _ _ _ _ _ before _ _ _ _ _ change _ _ ih =>
    exact after (l := {l with work := w}) ⟨ih.slots,ih.links⟩
      (before.work w).loaded.state.reserve.graph change

/-- A loaded program leaves a quarter of the addresses to new chains, and
its other tables are small beside the operations of the caller. -/
theorem input_stock (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : 4 * cells l.program ≤ 12751600004 + Usize.max ∧
      4 * l.program.links.val.length ≤ 3 * Usize.max := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  have few : 16 * ops.val.length ≤ Usize.max := by
    simp only [CallerTables.Fits] at fit
    omega
  have large := RustM3.Driver.platform
  have recovered : ∀ {b j}, cells b ≤ 3187900000 + 4 * ops.val.length →
      4 * b.links.val.length ≤ 3 * Usize.max →
      graph.Graph.slot b .Inferred = .ok (j,l.program) → 4 * cells l.program ≤ 12751600004 + Usize.max ∧
        4 * l.program.links.val.length ≤ 3 * Usize.max := by
    intro b j one two slot
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨v,push,slot⟩ := returned slot
    obtain ⟨_,same⟩ := Prod.mk.inj (Result.ok_injective slot)
    rw [← same]
    refine ⟨?_,two⟩
    simp only [cells,Host.pushedAny push,List.length_append,List.length_singleton] at one ⊢
    omega
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,_,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    have kept := (Unloaded.Flags.history history idle).2
    obtain ⟨size,links⟩ := first_stock read first placed native
    obtain ⟨one,two⟩ := price read
    have least := Nat.min_le_right t.val.length 2097152
    have count := kept.count
    refine recovered ?_ ?_ slot
    · rw [kept.other]
      simp only [cells] at size ⊢
      omega
    · rw [kept.other]
      change 4 * v.links.val.length ≤ _
      omega
  cases inputs with
  | none => exact (idle (Absent.Bill.no_root image (.inl rfl))).elim
  | some table =>
    have clean := imported_clean fit read run idle
    obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
      (SourceImage.sufficient (allocation_room read) fit)
    obtain ⟨_,_,_,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage run
    dsimp only at atEnd
    obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
    have stock := travelled path
    exact recovered ((Nat.le_add_right _ _).trans stock.slots)
      ((Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)).trans stock.links) slot

end RustM4.Configured.SourceScheduledRewriting
