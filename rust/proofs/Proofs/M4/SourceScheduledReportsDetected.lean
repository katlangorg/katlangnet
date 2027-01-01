import Proofs.M4.SourceScheduledReportsPatrolled
import Proofs.M4.SourceScheduledReportsCompose

/-! The detection reports of a settlement within its limits, from what the
settlement records, from the rows of the first scopes and from the answers
of the evidence. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement (returns finishes via Ground Held entry_ground opened)
open SourceScheduledChecks SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom settled_state opening_deep Deep)

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- Open. The evidence answers the questions about stored bodies and names.
`Evidence::support` adds a reason for every target that can supply a name and
charges nothing for it. So with 32-bit addresses a program with many targets
and many markers can fill the vector. -/
def Evidenced : Prop := ∀ l a s f k m g t h c n r p u z,
  Schedule.Rewrote l a s f k m g t h c n r p u z → m.failure = none →
    ∃ Fit, Settling a.program p s f Fit

/-- Open. A settlement within its limits records stored levels and stored
expressions. -/
def Located : Prop := ∀ l a s f k m, Schedule.Settled l a s f k m → m.failure = none →
  Recorded a.program f

/-- The rows of every first level, the two outer levels included. `listed`
proves it. -/
def Listed : Prop := ∀ l, Schedule.Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
  ∀ (i : Nat) v b, a.scopes.levels.val[i]? = some v → a.program.bodies.val[i]? = some b →
    (∀ r ∈ v.written.val, SourceScheduledResolution.Whole a.program r.value) ∧
      v.written.val.length ≤ rowCount a.program b

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {g p : graph.Graph} {t : scope.Scopes}

/-- A level after the settlement and the same level before it. -/
theorem former (track : Settlement.Tracks s t) {i : Nat} {v : scope.Level}
    (read : s.levels.val[i]? = some v) : ∃ w, t.levels.val[i]? = some w ∧ w.written = v.written ∧
      w.ingress = v.ingress ∧ w.occurrences = v.occurrences := by
  have place : (s.levels.val.map Settlement.position)[i]? = some (Settlement.position v) := by
    rw [List.getElem?_map,read]
    rfl
  rw [track.levels,List.getElem?_map] at place
  obtain ⟨w,was,eq⟩ := Option.map_eq_some_iff.mp place
  refine ⟨w,was,?_,?_,?_⟩
  · have := congrArg (fun x : scope.Level => x.written) eq
    simpa [Settlement.position] using this
  · have := congrArg (fun x : scope.Level => x.ingress) eq
    simpa [Settlement.position] using this
  · have := congrArg (fun x : scope.Level => x.occurrences) eq
    simpa [Settlement.position] using this

/-- The settlement keeps what the first scopes say about expressions. -/
theorem deep_kept (track : Settlement.Tracks s t) (deep : Deep g t) : Deep g s := by
  refine ⟨fun v hit n mem => ?_,fun n r m read up => ?_,fun v hit m way => ?_,deep.properties⟩
  · obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨w,was,_,_,same⟩ := former track read
    exact deep.uses w (List.mem_of_getElem? was) n (same ▸ mem)
  · rw [track.sites] at read
    exact deep.above n r m read up
  · obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨w,was,_,same,_⟩ := former track read
    exact deep.entrances w (List.mem_of_getElem? was) m (same.trans way)

/-- The settlement keeps the recorded expressions of all levels. -/
theorem visits_kept (track : Settlement.Tracks s t) :
    total occurrences s.levels.val = total occurrences t.levels.val := by
  have eq := congrArg (fun xs => (xs.map occurrences).sum) track.levels
  simp only [List.map_map,Function.comp_def,Settlement.position,occurrences] at eq
  exact eq

private theorem along {α : Type} (c : α → Nat) (xs : List α) :
    ((List.range xs.length).map fun i => (xs[i]?.map c).getD 0) = xs.map c := by
  apply List.ext_getElem (by simp)
  intro i h _
  simp only [List.length_map,List.length_range] at h
  simp [h]

/-- The fees of all bodies together. -/
theorem fees_total (levels : s.levels.val.length = g.bodies.val.length)
    (rows : ∀ (i : Nat) v b, s.levels.val[i]? = some v → g.bodies.val[i]? = some b →
      v.written.val.length ≤ rowCount g b) :
    ((List.range g.bodies.val.length).map (fee g s)).sum ≤
      g.bodies.val.length + total (bodyCost g) g.bodies.val + total occurrences s.levels.val := by
  have one : ((List.range g.bodies.val.length).map (fee g s)).sum ≤
      ((List.range g.bodies.val.length).map fun i =>
        (1 + (g.bodies.val[i]?.map (bodyCost g)).getD 0) +
          (s.levels.val[i]?.map occurrences).getD 0).sum := by
    apply List.sum_le_sum
    intro i hit
    have low := List.mem_range.mp hit
    have body := List.getElem?_eq_getElem low
    have level := List.getElem?_eq_getElem (levels ▸ low : i < s.levels.val.length)
    have := rows i _ _ level body
    unfold fee inner
    rw [body,level]
    simp only [Option.map_some,Option.getD_some]
    unfold bodyCost
    omega
  refine one.trans ?_
  rw [List.sum_map_add,List.sum_map_add,along,← levels,along,levels]
  simp [total]

private theorem widest {α : Type} {c : α → Nat} {xs : List α} {x : α} (hit : x ∈ xs) :
    c x ≤ (xs.map c).sum := at_most_total c hit

/-- The detection reports of a settlement within its limits. -/
theorem detecting_of (narrow : NarrowRoom) (few : FallbackRoom) (print : Printing)
    (located : Located) (listed : Listed) (evidence : Evidenced) : Schedule.Detecting := by
  intro l a s f k m g t h c n r p u z state clean _
  have printed := print _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clean
  have settled := state.toSettled
  obtain ⟨ground,_⟩ := settled_state narrow few settled clean
  have nodes := printed.loaded.1.trans printed.nodes
  have sight := sight_of narrow few settled clean printed.stable nodes printed.handles
  have page := paged settled ground printed.stable nodes.length_le
  obtain ⟨Fit,settling⟩ := evidence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clean
  have recorded := located _ _ _ _ _ _ settled clean
  have homes := (settled_read settled).homes.owners
  obtain ⟨input,⟨old,start⟩,run⟩ := settled
  have rows := listed l input a old start
  have actions := Expansion.ParserJobs.source_parser_actions
  have track := Settlement.tracks run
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
  have course : Course a.program p s f u Fit := {
    toSight := sight
    deep := deep_kept track deep
    located := recorded.levels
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
  obtain ⟨o,done,_⟩ := finishes
    (detection_runs course (first_reports input start).filed l.root root r.complete)
  exact ⟨o,done⟩

end RustM4.Configured.SourceScheduledReports
