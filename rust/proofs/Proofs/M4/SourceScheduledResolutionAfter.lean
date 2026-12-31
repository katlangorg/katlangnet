import Proofs.M4.SourceScheduleSettle
import Proofs.M4.SolverKeys
import Proofs.M4.SourceScheduledResolutionFits
import Proofs.M4.SourceScheduledResolutionFlags
import Proofs.M4.SourceScheduledResolutionLeaves
import Proofs.M4.SourceScheduledResolutionOpening

/-! The passes after the solver return. They order the inputs of every body,
publish them and, when a deferred region is present, compare what an open may
offer. Each pass keeps the sound scopes and facts. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement
open katlang_kernel.«structure».solve (Queue)

variable {g : graph.Graph} {z s : scope.Scopes} {p : prelude.Prelude} {f : «structure».Facts}

/-- Scopes that differ from others only in the two tables of noted names. -/
def Tabled (z s : scope.Scopes) : Prop :=
  s = {z with inferred := s.inferred, excluded := s.excluded}

private theorem Tabled.trans {u : scope.Scopes} (h : Tabled z s) (k : Tabled s u) :
    Tabled z u := by
  unfold Tabled at *
  rw [k,h]

private theorem Tabled.keeps (h : Tabled z s) {P : scope.Scopes → Prop}
    (all : ∀ x y, P {z with inferred := x, excluded := y}) : P s := by
  rw [h]
  exact all _ _

private theorem Tabled.deep (h : Tabled z s) (d : Deep g z) : Deep g s :=
  h.keeps fun _ _ => ⟨d.uses,d.above,d.entrances,d.properties⟩

private theorem Tabled.stored (h : Tabled z s) (d : Stored g z p) : Stored g s p :=
  h.keeps (P := fun s => Stored g s p) fun _ _ => ⟨d.links,d.owners,d.directive,d.rows⟩

private theorem Tabled.fitting (h : Tabled z s) (d : Fitting g z) : Fitting g s :=
  h.keeps fun x y => by
    obtain ⟨left,right,marks,small⟩ := d
    refine ⟨left,right,fun n => ?_,small⟩
    have := marks n
    generalize left n = a at this ⊢
    generalize right n = b at this ⊢
    induction this with
    | ends stop => exact .ends (s := {z with inferred := x, excluded := y}) stop
    | next read above stored mark _ ih =>
      exact .next (s := {z with inferred := x, excluded := y}) read above stored mark ih

/-- The state that a clean settlement leaves behind. -/
structure Sorted (g : graph.Graph) (z : scope.Scopes) (p : prelude.Prelude) (s : scope.Scopes)
    (f : «structure».Facts) : Prop where
  tabled : Tabled z s
  ground : Ground g s 302
  held : Held g f
  native : f.prelude = p

/-- The inputs of all bodies are put in order and published. -/
theorem inputs_ordered (h : Parted g z p s f) (deep : Deep g z) (fit : Fitting g z) :
    ∃ t u, «structure».order.Facts.order_inputs f g s = .ok (t,u) ∧ Sorted g z p u t := by
  have large : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  obtain ⟨⟨r,n,left,same,room⟩,all,small,native,_⟩ := h
  have one : Tabled r s := left.noted.same
  have both : Tabled z s := Tabled.trans same one
  have order : s.order = z.order := by rw [both]
  have cells : ∀ i, span s i = span z i := fun i => by rw [both]; rfl
  have first : ∀ i, span r i = span z i := fun i => by rw [same]; rfl
  have sum : SourceReachedSettlement.total s s.order.val =
      SourceReachedSettlement.total z z.order.val := by
    rw [order]
    unfold SourceReachedSettlement.total
    rw [List.map_congr_left (fun i _ => cells i)]
  have sum' : SourceReachedSettlement.total r r.order.val =
      SourceReachedSettlement.total z z.order.val := by
    rw [show r.order = z.order by rw [same]]
    unfold SourceReachedSettlement.total
    rw [List.map_congr_left (fun i _ => first i)]
  have few := left.few
  have chosen := left.noted.chosen
  obtain ⟨t,u,k,run,ok,noted⟩ := order_inputs_runs left.ground (both.deep deep) (both.fitting fit)
    (p := p) (fun i hit => by
      rw [cells]
      have := small i (order ▸ hit)
      omega)
    ⟨left.held,native,fun i x hit => by
      rw [cells,← first]
      have := (left.brief i x hit).1
      omega⟩ (by rw [sum]; omega)
  exact ⟨t,u,run,both.trans noted.same,left.ground.noted noted,ok.held,ok.native⟩

/-- The comparison of opened names returns and writes one flag of a level. -/
theorem verdicts_opened (h : Sorted g z p s f) (deep : Deep g z) (stored : Stored g z p)
    (room : g.bodies.val.length < Usize.max) :
    ∃ u, «structure».deferred.Facts.opened_verdicts f g s = .ok u ∧ Ground g u 302 := by
  obtain ⟨u,run,ok⟩ := finishes (opened_verdicts_runs (d := 302) fun i hit =>
    ⟨h.ground,by omega,h.tabled.deep deep,h.tabled.stored stored,h.held,h.native,room,
      h.ground.listed i hit⟩)
  exact ⟨u,run,ok.ground h.ground⟩

end RustM4.Configured.SourceScheduledResolution
