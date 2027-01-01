import Proofs.M4.SourceGainingEvidence
import Proofs.M4.SourceGainingPatrolled
import Proofs.M4.SourceLocatingSettled
import Proofs.M4.SourceReplayingPrinted
import Proofs.M4.SourceScheduledReportsDetected
import Proofs.M4.SourceScheduledReportsListed

/-! The reports of the detection for the planned stages. The walk reads the
settled program after the planned rewrite, and its evidence pays from a meter
with the limits of the operation. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement (finishes opened)
open SourceScheduledChecks SourceAdmission.SourceBranches
open SourceScheduledResolution (settled_state opening_deep)
open SourceLocating (source_located)
open SourceReplaying (Assured RowRoom Decided source_printed_rewrite source_rewritten_limits)
open SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites}

private theorem widest {α : Type} {c : α → Nat} {xs : List α} {x : α} (hit : x ∈ xs) :
    c x ≤ (xs.map c).sum := at_most_total c hit

/-- **The detection reports return for the code with the planned changes**,
on 32 and 64 bits. The meter of the operation stays as it was, or it takes
the first stop of the evidence, which is one of its own limits. -/
theorem source_gained_reports (q : Assured) (room : RowRoom)
    (state : Decided l a s f k m g t h c n)
    (run : planned.rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : m.failure = none) :
    ∃ e y, planned.reports.detection.Reports.detects a.reports p s f u (l.root,r.complete) z = .ok (e,y) ∧
      Filed (units p) e.imports ∧ (y = z ∨ z.failure = none ∧
        (y = {z with failure := some (.Work z.max_work)} ∨
          y = {z with failure := some (.Storage z.max_storage)})) := by
  have printed := source_printed_rewrite q room state run clean
  have limit := (source_rewritten_limits q room state run).2.2.2 clean
  have settled := state.toSettled
  obtain ⟨ground,_⟩ := settled_state q.narrow q.few settled clean
  have nodes := printed.loaded.1.trans printed.nodes
  have sight := sight_of q.narrow q.few settled clean printed.stable nodes printed.handles
  have page := paged settled ground printed.stable nodes.length_le
  have recorded := source_located _ _ _ _ _ _ settled clean
  have homes := (settled_read settled).homes.owners
  obtain ⟨input,⟨old,start⟩,settling⟩ := settled
  have rows := listed l input a old start
  have actions := Expansion.ParserJobs.source_parser_actions
  have track := Settlement.tracks settling
  obtain ⟨deep,_⟩ := opening_deep actions input start
  have bound := body_total actions input
  obtain ⟨_,_,_,links⟩ := Schedule.initial_counts actions input
  obtain ⟨same,_,_⟩ := opened start
  have uses : total occurrences a.scopes.levels.val ≤ a.program.nodes.val.length := by
    obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
    cases Result.ok_injective (call.symm.trans start)
    rw [same]
    exact SourceScheduledTables.visited first.owners
  have edges : Host.Storage.Traversable a.program a.program.bodies.val.length := by
    rw [same]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := id input
    exact edges
  have platform : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  rw [← same] at bound links
  have root : ∀ i, l.root = some i → i.val < a.program.bodies.val.length := by
    intro j hit
    rw [same]
    obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,made,image,_⟩ := id input
    have enter : l.root = some i := by
      obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
      exact same.trans root
    cases Option.some.inj (enter.symm.trans hit)
    obtain ⟨_,_,_,stored⟩ := image.position read enter
    exact (List.getElem?_eq_some_iff.mp stored).choose
  have settledRows : ∀ (i : Nat) v, s.levels.val[i]? = some v → ∃ w b,
      a.scopes.levels.val[i]? = some w ∧ a.program.bodies.val[i]? = some b ∧
        w.written = v.written := by
    intro i v read
    have low : i < a.program.bodies.val.length :=
      ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨w,was,eq,_⟩ := former track read
    exact ⟨w,_,was,List.getElem?_eq_getElem low,eq⟩
  have total_ := visits_kept track
  have fees := fees_total (g := a.program) (s := s) ground.levels (by
    intro i v b read body
    obtain ⟨w,b',was,body',eq⟩ := settledRows i v read
    cases Option.some.inj (body.symm.trans body')
    exact eq ▸ (rows i w b was body).2)
  unfold HostRules.linkUnits at links
  have detector : Detector a.program p s f := ⟨sight,deep_kept track deep,recorded.levels⟩
  obtain ⟨Fit,settling⟩ := source_gained_evidence detector (by
    have := a.program.nodes.property
    omega) limit
  have course : Course a.program p s f u z Fit := {
    toDetector := detector
    recorded := recorded
    named := by
      rw [same]
      exact SourceReachedSettlement.input_reads input
    places := printed.places
    targets := printed.targets
    sited := fun n r read => ground.levels ▸ homes n r read
    settling := settling
    tables := printed.loaded.2.1.trans printed.rows
    chains := printed.loaded.2.2.1.trans printed.links
    parts := fun b hit =>
      ⟨edges.properties b hit,fun x mem => ((edges.entries b hit).2.2.2.2.2 x mem).1⟩
    listed := by
      intro i v read r hit
      obtain ⟨w,b,was,body,eq⟩ := settledRows i v read
      exact (rows i w b was body).1 r (eq ▸ hit)
    short := by
      constructor
      · intro v hit
        have := widest (c := fun v : alloc.vec.Vec graph.Node => v.val.length) hit
        omega
      · intro v hit
        have := widest (c := fun v : alloc.vec.Vec graph.Link => v.val.length) hit
        omega
    files := page.room
    space := by omega }
  obtain ⟨⟨e,y⟩,done,filed,ends⟩ := finishes
    (detects_runs course (first_reports input start).filed l.root root r.complete)
  exact ⟨e,y,done,filed,ends⟩

end RustM4.Configured.SourceGaining
