import Proofs.M4.SourceSettlingDetected
import Proofs.M4.SourceChoosingBodies
import Proofs.M4.SourceScheduledRewritingDetection

/-! The first two premises of the selection: the fixed input `World`, and the
trees below all written rows. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel Ownership
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Grown Detected Inside Under detected_of ready blank_map)
open SourceScheduledSettlement (Summed Refers finishes select_runs)
open SourceChoosing (Tree Kept World Planted)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

/-- The source of a stored place is a recorded expression. -/
private theorem grown_kept (shape : Detected a s g t) {n : graph.Node}
    (low : n.val < g.nodes.val.length) (old : n.val < a.program.nodes.val.length → Placed s n) :
    Kept g t (Placed s) n := by
  obtain ⟨p,read⟩ : ∃ p, t.places.val[n.val]? = some p :=
    ⟨_,List.getElem?_eq_getElem (shape.places.symm ▸ low)⟩
  refine ⟨low,p,read,fun q origin => ?_⟩
  rcases shape.origins n.val p read q origin with ⟨same,inside⟩ | hit
  · obtain rfl : q = n := UScalar.eq_of_val_eq same
    exact old inside
  · exact hit

/-- A finished copy is a tree of the selection. -/
private theorem grown_tree (shape : Detected a s g t) {j : Nat} {n : graph.Node}
    (h : Grown a.program s g j n) : Tree g t (Placed s) j n := by
  induction h with
  | intro read parts old names member block _ size ih =>
    exact .intro (grown_kept shape (List.getElem?_eq_some_iff.mp read).choose old) read parts
      ⟨names,member,block⟩ ih size

theorem source_selection_rows (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    ∃ W, Planted g s t (Placed s) W := by
  obtain ⟨W,total,rows⟩ := source_detected_trees narrow few l a s f k m g t state clean
  have shape := detected_of narrow few state clean
  refine ⟨W,fun i v read => ?_,total⟩
  obtain ⟨w,trees,sum⟩ := rows i v read
  refine ⟨w,fun r hit => ?_,sum⟩
  obtain ⟨p,place,tree⟩ := trees r hit
  exact ⟨p,place,grown_tree shape tree⟩

/-- Every address of the detected program is stored. -/
theorem detected_inside (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) : Inside g := by
  have base := ready narrow few state.toSettled clean
  obtain ⟨settled,x,extend,detect,_⟩ := state
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  obtain ⟨⟨_,_⟩,run,moved,_⟩ := finishes (base.detects (N := Usize.max + 1)
    (blank_map input start) extend fun _ _ _ _ _ => Nat.lt_succ_of_le (by scalar_tac))
  cases Result.ok_injective (run.symm.trans (detect clean))
  exact moved.inside

theorem detected_under (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) : Under a.program g := by
  have shape := detected_of narrow few state clean
  exact ⟨shape.stable,shape.nodes,shape.rows,shape.links,shape.patterns⟩

/-- Stored handles of a summary stay stored while the program grows. -/
private theorem summed_over {b h : graph.Graph} (over : Under b h) {x : «structure».Summary}
    (old : Summed b x) : Summed h x := by
  have bodies := over.count
  have nodes := over.nodes.length_le
  have linked : ∀ v, SourceScheduledSettlement.Linked b v → SourceScheduledSettlement.Linked h v :=
      by
    intro v ok; unfold SourceScheduledSettlement.Linked at ok ⊢; rwa [bodies]
  have ended : ∀ v, SourceScheduledSettlement.Ended b v → SourceScheduledSettlement.Ended h v := by
    intro v ok; unfold SourceScheduledSettlement.Ended at ok ⊢; rwa [bodies]
  have spaced : ∀ v, SourceScheduledSettlement.Spaced b v → SourceScheduledSettlement.Spaced h v :=
      by
    intro v ok; unfold SourceScheduledSettlement.Spaced at ok ⊢; rwa [bodies]
  have within : ∀ v, SourceScheduledSettlement.Within b v → SourceScheduledSettlement.Within h v :=
      by
    intro v ok; unfold SourceScheduledSettlement.Within at ok ⊢; rwa [bodies]
  exact ⟨fun n eq => over.written (old.row n eq),linked _ old.link,ended _ old.endpoint,
    spaced _ old.surface,spaced _ old.direct,within _ old.target,within _ old.wait,
    fun p hit => bodies ▸ old.providers p hit,fun p hit => (old.inputs p hit).trans_le nodes⟩

/-- Stored handles of a reference stay stored while the program grows. -/
private theorem refers_over {b h : graph.Graph} (over : Under b h) {x : «structure».Reference}
    (old : Refers b x) : Refers h x := by
  have bodies := over.count
  have members := over.stable.members
  obtain ⟨resolution,route,receiver,written,provider⟩ := old
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold SourceScheduledSettlement.Selected at resolution ⊢; rwa [members]
  · unfold SourceScheduledSettlement.Routed at route ⊢; rwa [members]
  · unfold SourceScheduledSettlement.Spaced at receiver ⊢; rwa [bodies]
  · unfold SourceScheduledSettlement.Within at written ⊢; rwa [bodies]
  · unfold SourceScheduledSettlement.Provided at provider ⊢; rwa [bodies]

/-- A detected program is a fixed input of the selection. Its source expressions are the
recorded ones. -/
theorem source_selection_world (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    World g s f t (Placed s) := by
  have base := ready narrow few state.toSettled clean
  have under := detected_under narrow few state clean
  have inside := detected_inside narrow few state clean
  obtain ⟨_,_,_,_,_,_,built,_⟩ := settled_built state.toSettled
  have ground := base.known.ground
  have held := base.known.held
  have bodies := under.count
  have members := under.stable.members
  have first : ∀ {n e}, Placed s n → g.nodes.val[n.val]? = some e →
      a.program.nodes.val[n.val]? = some e := by
    rintro n e ⟨v,mem,hit⟩ read
    have low := (ground.occurrences v mem n hit).low
    have here := List.getElem?_eq_getElem low
    rw [under.read here] at read
    rw [here,read]
  have whole : ∀ {n}, Placed s n → SourceScheduledResolution.Whole a.program n :=
    fun ⟨v,mem,hit⟩ => base.known.uses v mem _ hit
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro n ⟨v,mem,hit⟩
    rw [held.references]
    exact (ground.occurrences v mem n hit).low
  · rintro n ⟨v,mem,hit⟩
    exact under.written (ground.occurrences v mem n hit)
  · intro n e x b c here read term
    have read := first here read
    exact built.parts n e [tagged .Grace x] here read (by rw [term]; rfl) _ List.mem_cons_self
  · intro n e x r here read term
    have read := first here read
    obtain ⟨es,parts⟩ := (whole here).parts read
    have known := parts
    rw [term] at known
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp known
    exact built.parts n e _ here read parts _ List.mem_cons_self
  · intro n e x i y o c here read term
    have read := first here read
    obtain ⟨es,parts⟩ := (whole here).parts read
    have known := parts
    rw [term] at known
    have hit : tagged .Fallback c ∈ es := by
      cases o with
      | none => cases Option.some.inj known; simp
      | some r =>
        obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp known
        simp
    exact built.parts n e _ here read parts _ hit
  · rw [members,bodies]; exact ground.members
  · exact fun x hit => (inside.bodies x hit).2.1
  · rw [bodies]; exact ground.levels
  · rw [bodies,← ground.levels]; exact built.parents
  · rw [members]; exact fun v mem q eq => built.seats v mem _ eq
  · rw [bodies]
    intro r hit
    obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp hit
    obtain ⟨n,rfl⟩ : ∃ n : graph.Node, n.val = i := Lowering.address (low.trans_le s.sites.property)
    exact base.known.owners n r (by rw [List.getElem?_eq_getElem low,read])
  · rw [bodies]; exact held.summaries
  · exact fun x hit => summed_over under (held.summed x hit)
  · exact fun r hit => refers_over under (held.refers r hit)
  · rw [members]; exact base.known.recovered
  · intro i n low
    obtain ⟨o,run,_⟩ := finishes (select_runs ground (ground.climb i (bodies ▸ low)) n .Lexical)
    exact ⟨o,run⟩

end RustM4.Configured.SourceSettling
