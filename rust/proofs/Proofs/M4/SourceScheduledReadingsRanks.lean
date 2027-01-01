import Proofs.M4.SourceScheduledReadingsMoves
import Proofs.M4.RootRows

/-! What a complete derivation leaves. Its levels are the levels of its first
step, and every requirement names an owner that the levels contain. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel RustM2
open Access Access.Root

variable {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts} {map : overlay.Map}
  {id : graph.Instance} {x y z : Flow}

/-- A flow that still runs has run before, with the same levels. -/
def Leveled (x y : Flow) : Prop :=
  y.clock.failure = none → x.clock.failure = none ∧ y.levels = x.levels

theorem Leveled.refl (x : Flow) : Leveled x x := fun clear => ⟨clear,rfl⟩

theorem Leveled.trans (h : Leveled x y) (k : Leveled y z) : Leveled x z := fun clear =>
  ⟨(h (k clear).1).1,(k clear).2.trans (h (k clear).1).2⟩

theorem leveled (h : Recorded x y) : Leveled x y := fun clear => ⟨(h clear).1,(h clear).2.1⟩

private abbrev Flat (x : Flow) (r : Result Flow) : Prop := Returns (fun y => Leveled x y) r

open exposure.collect.Flow in
private theorem rows (root : Option graph.Instance) : ∀ it x,
    Flat x (body_loop0 it x g s facts map id root id) := by
  intro it x
  suffices ∀ ns, Rest it ns →
      Flat x (body_loop0 it x g s facts map id root id) from this _ rfl
  intro ns
  induction ns generalizing it x root with
  | nil =>
    intro tail z run
    rw [body_loop0,exhausted tail] at run
    simp only [bind_ok,uncurry_apply_pair] at run
    cases Result.ok_injective run
    exact .refl x
  | cons n ns ih =>
    intro tail z run
    obtain ⟨j,next,rest⟩ := more tail
    rw [body_loop0,next] at run
    simp only [bind_ok,uncurry_apply_pair] at run
    obtain ⟨⟨r,it',b⟩,same,run⟩ := returned run
    have eq : it' = j := by
      cases root with
      | none => cases Result.ok_injective same; rfl
      | some r =>
        obtain ⟨_,_,same⟩ := returned same
        cases Result.ok_injective same
        rfl
    have rest : Rest it' ns := eq ▸ rest
    obtain ⟨⟨y,k⟩,row,run⟩ := returned run
    obtain ⟨u,call,run⟩ := returned run
    have first : Leveled x y := by
      cases b with
      | false => cases Result.ok_injective row; exact .refl x
      | true => exact leveled (installed (f := x) (root := id) row).1.recorded
    exact (first.trans (leveled (expression id g s facts map y (id,k) n u call).2)).trans
      (ih r it' u rest z run)

open exposure.collect.Flow in
private theorem arms (k : Slot) : ∀ it x, Flat x (body_loop3 it x k) := by
  apply body_loop3.fixpoint_induct k (motive := fun loop => ∀ it x, Flat x (loop it x))
  · frame_admissible
  · intro loop ih it x z run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some a =>
      obtain ⟨y,step,run⟩ := returned run
      exact (leveled (connect k x a.body k y step).2).trans (ih j y z run)

private theorem one_body (root : Option graph.Instance) (x : Flow) :
    Flat x (exposure.collect.Flow.body x g s facts map id root) := by
  refine body_frame (P := fun y r => Flat y r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro α y m k h out call
    obtain ⟨a,step,tail⟩ := returned call
    exact h a step out tail
  · intro x m k first next out call
    obtain ⟨a,step,tail⟩ := returned call
    exact (first a step).trans (next a out tail)
  · intro x z run
    cases Result.ok_injective run
    exact .refl x
  · exact fun y m z run => leveled (reading id y g m id z run).2
  · exact fun y _ z run => leveled (opens id g s facts map y id z run).2
  · exact fun y it _ => rows root it y
  · exact fun y it => arms id it y
  · exact fun y n _ z run => leveled (expression id g s facts map y (id,id) n z run).2
  · exact fun y n z run => leveled (reference id g s facts map y id n z run).2

private theorem gathered (root : graph.Instance) : ∀ it x,
    Flat x (later it x g s facts map root) := by
  unfold later
  apply exposure.collect.Flow.collect_loop0.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
    s.module_reads facts map (some root) (motive := fun loop => ∀ it x, Flat x (loop it x))
  · frame_admissible
  · intro loop ih it x z run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some site =>
      obtain ⟨⟨b,m⟩,paid,run⟩ := returned run
      have bill : Leveled x {x with clock := m} := leveled (Charge.spend paid).recorded
      cases b with
      | false => cases Result.ok_injective run; exact bill
      | true =>
        obtain ⟨y,visit,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨it',_,run⟩ := returned run
        obtain ⟨u,step,run⟩ := returned run
        exact ((bill.trans (one_body (some root) _ y visit)).trans
          (leveled (assignments site g s facts map site it' y u step).2)).trans (ih j u z run)

private theorem spread (k : Slot) (n : exposure.Need) : ∀ x i,
    Flat x (exposure.settle.Flow.propagate_loop x k n i) := by
  apply exposure.settle.Flow.propagate_loop.fixpoint_induct k n
    (motive := fun loop => ∀ x i, Flat x (loop x i))
  · frame_admissible
  · intro loop ih x i z run
    dsimp only at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some reader =>
      obtain ⟨⟨b,m⟩,paid,run⟩ := returned run
      have bill : Leveled x {x with clock := m} := leveled (Charge.spend paid).recorded
      cases b with
      | false => cases Result.ok_injective run; exact bill
      | true =>
        obtain ⟨y,step,run⟩ := returned run
        obtain ⟨j,_,run⟩ := returned run
        exact (bill.trans (leveled (recorded_include step))).trans (ih y j z run)

private theorem solved_loop : ∀ x, Returns (fun z => z.2.2.2.2.2.2.2.2.2.failure = none →
    x.clock.failure = none ∧ z.1 = x.levels) (exposure.settle.Flow.solve_loop x) := by
  apply exposure.settle.Flow.solve_loop.fixpoint_induct
    (motive := fun loop => ∀ x, Returns (fun z => z.2.2.2.2.2.2.2.2.2.failure = none →
      x.clock.failure = none ∧ z.1 = x.levels) (loop x))
  · frame_admissible
  · intro loop ih x z run clear
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨clear,rfl⟩
    | some job =>
      obtain ⟨k,n⟩ := job
      obtain ⟨⟨b,m⟩,paid,run⟩ := returned run
      have bill : Leveled x {x with clock := m} := leveled (Charge.spend paid).recorded
      cases b with
      | false => cases Result.ok_injective run; exact bill clear
      | true =>
        obtain ⟨y,step,run⟩ := returned run
        obtain ⟨good,same⟩ := ih y z run clear
        have all : Leveled x y := Leveled.trans (y := {x with work := w, clock := m})
          (fun c => bill c) (spread k n _ _ y step)
        exact ⟨(all good).1,same.trans (all good).2⟩

private theorem solved (run : exposure.settle.Flow.solve x = .ok y) : Leveled x y := by
  unfold exposure.settle.Flow.solve at run
  obtain ⟨⟨l,v,v1,v2,i,i1,i2,i3,p,m⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact solved_loop x _ loop

/-- The levels of a complete derivation climb without a loop. -/
theorem derived_levels {m t : budget.Meter} {b : Bool} {e : exposure.Exposure}
    (run : exposure.derive g s facts map (some id) b m = .ok (e,t)) (full : e.complete = true)
    (order : Forest (physical g s)) :
    ∃ paths, Tree e.levels paths ∧ e.levels.links.val.length = g.bodies.val.length := by
  obtain ⟨_,proof⟩ := derived run full
  obtain ⟨new,start,final,created,collected,settled,_,_,levels,clock⟩ := proof.actual
  obtain ⟨_,_,length,_,paths,tree⟩ := initialized created order
  have clear : final.clock.failure = none := by rw [clock]; exact proof.clear
  unfold exposure.collect.Flow.collect at collected
  obtain ⟨it,_,call⟩ := returned collected
  have all := (gathered id it new start call).trans (solved settled) clear
  rw [← levels,all.2]
  exact ⟨paths,tree,length⟩

end RustM4.Configured.SourceScheduledReadings
