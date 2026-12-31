import Proofs.M4.SourceScheduledRewritingState
import Proofs.M4.SourceAppendFallback
import Proofs.M4.SourcePreludePlacement
import Proofs.M4.SourceSlotSteps
import Proofs.M4.SourceDocumentLoad
import Proofs.M4.SourceParserActions

/-! The receivers of dots. The parser counts the receivers below each of its
expressions, also below one that no output reaches. A loader appends whole
documents and turns an expression at most into a block. So in every loaded
program each chain of receivers ends. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas.Std katlang_kernel Lowering RustM2
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open Configured.Absent (Growth appended_arrays)
open modules.acquire hiding Step

variable {g h v : graph.Graph} {l k b : Loader} {o : Origin} {r out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List modules.acquire.Step} {x : modules.acquire.Step}
  {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ns ms : List graph.Expression} {e : graph.Expression}

/-- Every chain of plain receivers in a table of expressions ends. -/
def Chained (ns : List graph.Expression) : Prop := ∃ rank : Nat → Nat,
  ∀ (i : Nat) e q w z f, ns[i]? = some e → e.term = .Dot q w z none f →
    q.val < ns.length ∧ rank q.val < rank i

private def Bare (e : graph.Expression) : Prop := ∀ q w z f, e.term ≠ .Dot q w z none f

private theorem Chained.set (old : Chained ns) (bare : Bare e) (j : Nat) :
    Chained (ns.set j e) := by
  obtain ⟨rank,down⟩ := old
  refine ⟨rank,fun i x q w z f read dot => ?_⟩
  rw [List.length_set]
  by_cases same : j = i
  · subst same
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.length_set] at low
    rw [List.getElem?_set_self low] at read
    cases Option.some.inj read
    exact (bare q w z f dot).elim
  · rw [List.getElem?_set_ne same] at read
    exact down i x q w z f read dot

/-- Later entries repeat earlier ones or have no plain receiver. -/
private theorem Chained.more (old : Chained ns)
    (keep : ∀ (i : Nat) e, ns[i]? = some e → ms[i]? = some e)
    (new : ∀ e ∈ ms, e ∈ ns ∨ Bare e) : Chained ms := by
  obtain ⟨rank,down⟩ := old
  let n := ns.length
  let top := ((List.range n).map rank).sum
  have most : ∀ q, q < n → rank q ≤ top := fun q low =>
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.mpr low))
  have grow : ∀ q, q < n → q < ms.length := fun q low =>
    (List.getElem?_eq_some_iff.mp (keep q _ (List.getElem?_eq_getElem low))).choose
  refine ⟨fun i => if i < n then rank i else top + 1,fun i x q w z f read dot => ?_⟩
  by_cases low : i < n
  · have same := keep i _ (List.getElem?_eq_getElem low)
    cases Option.some.inj (same.symm.trans read)
    obtain ⟨inside,less⟩ := down i _ q w z f (List.getElem?_eq_getElem low) dot
    refine ⟨grow _ inside,?_⟩
    have inside : q.val < n := inside
    simp only [low,inside,↓reduceIte]
    exact less
  · rcases new x (List.mem_of_getElem? read) with hit | bare
    · obtain ⟨j,at_,eq⟩ := List.mem_iff_getElem.mp hit
      obtain ⟨inside,_⟩ := down j x q w z f (List.getElem?_eq_some_iff.mpr ⟨at_,eq⟩) dot
      refine ⟨grow _ inside,?_⟩
      have inside : q.val < n := inside
      have := most q.val inside
      simp only [low,inside,↓reduceIte]
      omega
    · exact (bare q w z f dot).elim

open ParserRoom.Meter (Ranked) in
/-- The parser ranks every expression of a document. -/
private theorem ranked_parse (read : parser.parse t cap profile = .ok d) : Ranked d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,_,_,_,_,q,seen,_,tree⟩ := ParserRoom.actual le read
    obtain ⟨_,_,funded⟩ := ParserRoom.Meter.ledger ParserRoom.Meter.actions seen
    exact tree ▸ funded.1.ranked
  · obtain ⟨_,again,_,blank,_⟩ := RustM3.source_limit t cap profile (by omega)
    cases Result.ok_injective (again.symm.trans read)
    have cost := ParserRoom.Meter.tokenless_cost read blank
    unfold ParserRoom.Meter.cells ParserRoom.TablesUsed at cost
    intro e hit
    rw [List.eq_nil_of_length_eq_zero (by omega : d.tree.nodes.val.length = 0)] at hit
    cases hit

open ParserRoom.Meter (Ranked) in
/-- A document brings its own ranks. -/
private theorem Chained.appended {unit : graph.Unit} (old : Chained g.nodes.val)
    (tree : Ranked d.tree) (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Chained h.nodes.val := by
  obtain ⟨keep,_⟩ := appended_arrays index fit.tables call
  obtain ⟨a,_,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Growth.owners rest (by simp [enumerated]) pass).adds
  have size := sizes.nodes
  suffices first : Chained a.nodes.val from
    first.more adds.preserved fun e hit => (adds.terms e hit).imp_right fun extra q w z f dot => by
      rw [dot] at extra
      cases extra
  obtain ⟨rank,down⟩ := old
  let n := g.nodes.val.length
  refine ⟨fun i => if i < n then rank i else match d.tree.nodes.val[i - n]? with
    | some e => e.chain.val
    | none => 0,fun i x q w z f read dot => ?_⟩
  by_cases low : i < n
  · have same := (adds.preserved i x read).symm.trans (keep i _ (List.getElem?_eq_getElem low))
    cases Option.some.inj same
    obtain ⟨inside,less⟩ := down i _ q w z f (List.getElem?_eq_getElem low) dot
    refine ⟨by omega,?_⟩
    have inside : q.val < n := inside
    simp only [low,inside,↓reduceIte]
    exact less
  · have bound := (List.getElem?_eq_some_iff.mp read).choose
    rw [size] at bound
    have inside : i - n < d.tree.nodes.val.length := by omega
    have raw := List.getElem?_eq_getElem inside
    generalize d.tree.nodes.val[i - n] = y at raw
    obtain ⟨_,found,image,_⟩ := data.nodes _ _ raw
    change a.nodes.val[n + _]? = _ at found
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt low)] at found
    cases Option.some.inj (read.symm.trans found)
    rw [dot] at image
    generalize form : y.form = u at image
    cases image with
    | @dot m _ _ _ _ _ _ _ edge _ _ _ =>
      have ok := tree y (List.mem_of_getElem? raw)
      rw [form] at ok
      obtain ⟨_,p,at_,less⟩ := ok
      have move : q.val = n + m.val := edge
      have there := (List.getElem?_eq_some_iff.mp at_).choose
      refine ⟨by omega,?_⟩
      have high : ¬ q.val < n := by omega
      have back : q.val - n = m.val := by omega
      simp only [low,high,↓reduceIte,back,at_,raw]
      exact less

private theorem Chained.start {ops p region} (read : parser.parse t cap profile = .ok d)
    (first : graph.Graph.empty = .ok g) (call : lower.append 0#usize t d g = .ok (region,h))
    (native : prelude.install h ops = .ok (p,v)) : Chained v.nodes.val := by
  obtain ⟨index,budget⟩ := root_budget read first
  obtain ⟨rfl,_⟩ := Lowering.SlotCount.appended call
  have none : g.nodes.val = [] := List.length_eq_zero_iff.mp (ParserRoom.offsets first).nodes
  rw [(source_prelude_placement native).1]
  refine Chained.appended ⟨fun _ => 0,fun i e q w z f at_ => ?_⟩ (ranked_parse read) index budget call
  rw [none] at at_
  cases at_

private theorem Chained.mark {id unit} (p : Chained g.nodes.val) (edit : Marked g h id unit) :
    Chained h.nodes.val := by
  obtain ⟨_,_,_,rfl,_⟩ := edit
  exact p

private theorem Chained.flags {ps} (p : Chained g.nodes.val) (marks : SourceImage.Flags g ps h) :
    Chained h.nodes.val := by
  induction marks with
  | none => exact p
  | next edit _ ih => exact ih (p.mark edit)

private theorem Chained.splice {node holder id} (p : Chained g.nodes.val)
    (edit : Replacement g h node holder id) : Chained h.nodes.val := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    rw [set]
    refine p.set ?_ _
    intro q w z f eq
    cases eq
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact p

private theorem fetched {q : Request} {item : SourceImage.Resource} (p : Chained g.nodes.val)
    (cap : Capacity g (spare 380 l))
    (step : Fetch l g r q item units todo k h out ids tasks) : Chained h.nodes.val := by
  cases step with
  | depth | count | nested => exact p
  | @request width _ _ _ _ _ v depth count fit log answer =>
    have cost := sent_cost count log 380
    rw [← cost] at cap
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact p
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate => exact p
      | invalid saved | deep saved => exact p
      | @entered s sources out arena root a left held k xs saved clean low put _ _ _ scan eq =>
        have b := saved.cost 380
        obtain ⟨ready,amount⟩ := saved.budget clean Discovery.allocation_rate cap
        have read := saved.parsed
        have same : s.text = text := congrArg modules.source.Source.text saved.entry
        rw [←same] at read
        have fit := Imported.budget (u := Imported.next l) read
          (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
        exact (p.appended (ranked_parse read) ready.indexed fit put.appended.1).mark put.tagged

private theorem after (p : Chained g.nodes.val) (cap : Capacity g (spare 380 l))
    (step : Effect o l g r units todo x k h out ids tasks) : Chained h.nodes.val := by
  cases step with
  | refused => exact p
  | deferred tag run =>
    obtain ⟨_,_,marks,_⟩ := flag_write (Loading.postponed tag run)
    exact p.flags marks
  | fresh _ _ fetch => exact fetched p cap fetch
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact p
    | paid _ _ _ edit _ => exact p.splice edit
  | closed _ _ edit _ => exact p.splice edit

private theorem travelled (path : Journey 380 o l g r units tasks) : Chained g.nodes.val := by
  induction path with
  | beginAt first =>
    cases first with
    | @start t cap empty lowered root a reports prior names xs fit legal read clean stage _
        _ _ _ _ built _ _ w _ =>
      exact (Chained.start read stage.first stage.appended stage.install : Chained o.graph.nodes.val)
  | @advance l _ _ _ _ _ w _ _ _ _ _ _ before _ _ _ _ _ change _ _ ih =>
    exact after (l := {l with work := w}) ih (before.work w).loaded.state.reserve.graph change

/-- Every chain of plain receivers in an admitted program ends. -/
theorem input_chained (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) : Chained l.program.nodes.val := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  have recovered : ∀ {b j}, Chained b.nodes.val → graph.Graph.slot b .Inferred = .ok (j,l.program) →
      Chained l.program.nodes.val := by
    intro b j one slot
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨v,push,slot⟩ := returned slot
    obtain ⟨_,same⟩ := Prod.mk.inj (Result.ok_injective slot)
    rw [← same]
    exact one
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,_,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    have kept := (Unloaded.Flags.history history idle).2
    refine recovered ?_ slot
    rw [kept.other]
    exact (Chained.start read first placed native : Chained v.nodes.val)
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
    exact recovered (travelled path) slot

end RustM4.Configured.SourceScheduledRewriting
