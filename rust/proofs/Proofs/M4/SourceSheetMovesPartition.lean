import Proofs.M4.SourceSheetMovesSingle
import Proofs.M4.SourceRunsChecks

/-! A singleton domain with no reads. The only system lookup in both
passes is equation zero, and only its reads are used. Compare to a
closed run through the extracted depth-first search. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

open signature (System Equation Key)
open Configured.SourceFinalSurvey
open Configured.SourceScheduledSettlement (finishes)
open Configured.SourceFinalPlans (empty_selection source_begun)

variable {y z : signature.System} {i : graph.Instance} {ids : List graph.Instance}

open signature.rounds (Reading)
open signature.regions (Regions)
open signature.components (Domain Partition)
open Configured.Idle (one)
variable {r r' : Reading} {ks : Slice Key} {link : Bool} {v : signature.Answer}
  {vs : alloc.vec.Vec (Option signature.Answer)} {t : Turn p}

open RustM4.SourceRuns
open signature.components (Edges)
variable {gs : Partition} {dom : Domain} {rs : Regions}

private def bare : System :=
  ⟨alloc.vec.Vec.new _,singleton (rootEquation false),0#usize,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

private noncomputable def model : KernelRuns.signature.System :=
  .mk Vect.empty (Vect.of [.mk 0 0 false Vect.empty]) 0 Vect.empty Vect.empty Vect.empty
    Vect.empty Vect.empty

private theorem represents : model.same bare := by
  unfold model bare
  constructor
  · exact SourceRuns.Lists.empty
  · apply SourceRuns.Lists.of
    constructor
    · constructor
      · rfl
      · rfl
      · rfl
      exact SourceRuns.Lists.empty
    constructor
  · rfl
  all_goals exact SourceRuns.Lists.empty

private noncomputable def partition := do
  let d ← KernelRuns.signature.components.Domain.of model (Vect.of [0])
  let p ← KernelRuns.signature.components.Domain.groups d model Vect.empty true
  KernelRuns.signature.components.Partition.rec (motive := fun _ => Option (List (List Nat)))
    (fun groups _ => some (groups.items.map Vect.items)) p

private theorem computed : partition = some [[0]] := by by_running

private theorem bare_group (keys : ks.val = [0#usize])
    (a : Domain.of bare ks = .ok dom)
    (b : Domain.groups dom bare (Array.to_slice (Aeneas.Std.Array.empty Bool)) true = .ok gs) :
    ∃ v, gs.groups.val = [v] ∧ v.val = [0#usize] := by
  have check := computed
  unfold partition at check
  obtain ⟨d,start,check⟩ := Option.bind_eq_some_iff.mp check
  obtain ⟨p,finish,check⟩ := Option.bind_eq_some_iff.mp check
  have copy : Slc Num (Vect.of [0]) ks := by
    unfold Slc
    rw [keys]
    apply SourceRuns.Lists.of
    constructor
    · rfl
    constructor
  obtain ⟨_,run,same⟩ := KernelRuns.signature.components.Domain.of.same _ _ represents _ _ copy _ start
  cases Result.ok_injective (run.symm.trans a)
  obtain ⟨_,last,agree⟩ := KernelRuns.signature.components.Domain.groups.same _ _ same _ _ represents
    Vect.empty (Array.to_slice (Aeneas.Std.Array.empty Bool)) SourceRuns.Lists.empty true true rfl _ finish
  cases Result.ok_injective (last.symm.trans b)
  induction agree using KernelRuns.signature.components.Partition.same.rec with
  | mk xs ys groups _ _ _ =>
    change some (xs.items.map Vect.items) = some [[0]] at check
    obtain ⟨x,one,first⟩ := List.map_eq_singleton_iff.mp (Option.some.inj check)
    have items := SourceRuns.Lists.items groups
    rw [one] at items
    change ∃ v, ys.val = [v] ∧ v.val = [0#usize]
    generalize ys.val = cells at items ⊢
    cases items with
    | cons _ v cell _ _ suffix =>
      cases suffix
      have entry := SourceRuns.Lists.items cell
      rw [first] at entry
      refine ⟨v,rfl,?_⟩
      generalize v.val = vs at entry ⊢
      cases entry with
      | cons _ k value _ _ tail =>
        cases tail
        rw [UScalar.eq_of_val_eq (show k.val = (0#usize).val from value)]

private theorem like_bare (keys : ks.val = [0#usize])
    (system : y.equations.val = [rootEquation link]) :
    Domain.of y ks = Domain.of bare ks := by
  have rest : Rest (⟨⟨ks,0⟩,0#usize⟩ : RustM4.Cursor Key).iter [0#usize] := by simp [RustM2.Rest,keys]
  obtain ⟨j,step,tail,_⟩ := RustM4.advance rest (by simp; scalar_tac)
  have last : ∀ sys p g l, Domain.of_loop0 j sys p g l = .ok (p,g,l) := by
    intro sys p g l
    rw [Domain.of_loop0,RustM4.last tail,bind_ok]
    rfl
  have one : ∀ p g, Domain.of_loop0 ⟨⟨ks,0⟩,0#usize⟩ y p g (alloc.vec.Vec.new _) =
      Domain.of_loop0 ⟨⟨ks,0⟩,0#usize⟩ bare p g (alloc.vec.Vec.new _) := by
    intro p g
    conv => rhs; rw [Domain.of_loop0]
    rw [Domain.of_loop0,step,bind_ok,bind_ok]
    simp only [uncurry_apply_pair,signature.System.equation,deref_val,fetch,system,last]
    simp [bare,Configured.Idle.singleton,rootEquation]
  simp only [Domain.of,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,one]

private theorem same_group {cs : Slice Bool} (keys : dom.keys.val = [0#usize])
    (system : y.equations.val = [rootEquation link]) :
    Domain.groups dom y cs true = Domain.groups dom bare cs true := by
  let ks := alloc.vec.Vec.deref dom.keys
  have rest : Rest (⟨⟨ks,0⟩,0#usize⟩ : RustM4.Cursor Key).iter [0#usize] := by simp [RustM2.Rest,ks,keys]
  obtain ⟨j,step,tail,_⟩ := RustM4.advance rest (by simp; scalar_tac)
  have last : ∀ sys e, Domain.edges_loop0 j dom.positions sys cs true e = .ok e := by
    intro sys e
    rw [Domain.edges_loop0,RustM4.last tail,bind_ok]
    rfl
  have one : ∀ e, Domain.edges_loop0 ⟨⟨ks,0⟩,0#usize⟩ dom.positions y cs true e =
      Domain.edges_loop0 ⟨⟨ks,0⟩,0#usize⟩ dom.positions bare cs true e := by
    intro e
    conv => rhs; rw [Domain.edges_loop0]
    rw [Domain.edges_loop0,step,bind_ok,bind_ok]
    simp only [uncurry_apply_pair,signature.System.equation,deref_val,fetch,system,last]
    simp [bare,Configured.Idle.singleton,rootEquation]
  unfold ks at one
  have equal : Domain.edges dom y cs true = Domain.edges dom bare cs true := by
    simp only [Domain.edges,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,one]
  unfold Domain.groups
  rw [equal]

theorem group (keys : ks.val = [0#usize]) (system : y.equations.val = [rootEquation link])
    (a : Domain.of y ks = .ok dom)
    (b : Domain.groups dom y (Array.to_slice (Aeneas.Std.Array.empty Bool)) true = .ok gs) :
    ∃ v, gs.groups.val = [v] ∧ v.val = [0#usize] := by
  rw [same_group (domain keys system a).2 system] at b
  rw [like_bare keys system] at a
  exact bare_group keys a b

end RustM4.Sheet.SourceSheetMoves.Tables
