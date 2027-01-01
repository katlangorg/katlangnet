import Proofs.M4.SourceSelectingBorders
import Proofs.M4.SourceSelectingUnit

/-! The equations of the units are counted once. So the bounds of a survey hold
for all units together. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g : graph.Graph} {s : scope.Scopes} {y z : signature.System} {xs : List Key} {os own : List graph.Instance}
  {W : graph.Instance → Nat} {M N P : Nat}

/-- The body of an equation. -/
def home (y : signature.System) (k : Key) : graph.Instance := ((y.equations.val[k.val]?).map fun e => e.owner).getD 0#usize

theorem owned_homes (h : Owned y xs os) : os = xs.map (home y) := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨e,read,own⟩ := one
    simp [home,read,own,←ih]

theorem homes_owned : ∀ {xs : List Key}, (∀ k ∈ xs, k.val < y.equations.val.length) → Owned y xs (xs.map (home y))
  | [], _ => .nil
  | k::xs, low => by
    have read := List.getElem?_eq_getElem (low k (by simp))
    exact .cons ⟨_,read,by simp [home,read]⟩ (homes_owned fun k h => low k (by simp [h]))

theorem owned_low (h : Owned y xs os) : ∀ k ∈ xs, k.val < y.equations.val.length := by
  induction h with
  | nil => intro k mem; cases mem
  | cons one _ ih =>
    intro k mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨e,read,_⟩ := one
      exact (List.getElem?_eq_some_iff.mp read).1
    · exact ih k mem

theorem home_kept (same : z.equations.val.map (fun e => (e.owner,e.own,e.link)) =
    y.equations.val.map fun e => (e.owner,e.own,e.link)) (k : Key) : home z k = home y k := by
  have := congrArg (fun l => (l[k.val]?).map Prod.fst) same
  simp only [List.getElem?_map,Option.map_map,Function.comp_def] at this
  unfold home
  rw [this]

/-- Distinct places of a list count at most the whole list. -/
theorem picked_le {α : Type} (f : α → Nat) (xs : List α) {is : List Usize} (once : is.Nodup)
    (low : ∀ i ∈ is, i.val < xs.length) : (is.map fun i => ((xs[i.val]?).map f).getD 0).sum ≤ (xs.map f).sum := by
  let F : Nat → Nat := fun i => ((xs[i]?).map f).getD 0
  have left : (is.map fun i => ((xs[i.val]?).map f).getD 0).sum = ((is.map UScalar.val).map F).sum := by
    simp [F,List.map_map,Function.comp_def]
  have right : (xs.map f).sum = ((List.range xs.length).map F).sum := by
    congr 1
    apply List.ext_getElem?
    intro i
    by_cases h : i < xs.length
    · simp [F,h]
    · simp [h]
  have distinct : (is.map UScalar.val).Nodup := once.map fun a b eq => UScalar.eq_of_val_eq eq
  rw [left,right,←List.sum_toFinset F distinct,←List.sum_toFinset F List.nodup_range]
  refine Finset.sum_le_sum_of_subset ?_
  intro i mem
  simp only [List.mem_toFinset,List.mem_map,List.mem_range] at mem ⊢
  obtain ⟨k,here,rfl⟩ := mem
  exact low k here

/-- The places that the units `is` may visit. -/
def cost (W : graph.Instance → Nat) (y : signature.System) (is : List Usize) : Nat :=
  (is.map fun i => ((y.units.val[i.val]?).map fun v => (v.val.map fun k => W (home y k)).sum).getD 0).sum

/-- The equations of the units `is`. -/
def width (y : signature.System) (is : List Usize) : Nat :=
  (is.map fun i => ((y.units.val[i.val]?).map fun v => v.val.length).getD 0).sum

theorem Units.keys (h : Units s y own) : Keys y (y.units.val.flatMap fun v => v.val) := by
  refine ⟨?_,owned_low h.owned⟩
  have once := h.once
  have eq : (y.units.val.flatMap fun v => v.val.map fun k => k.val) = (y.units.val.flatMap fun v => v.val).map UScalar.val := by
    rw [List.map_flatMap]
  rw [eq] at once
  exact once.of_map _

theorem Units.part (h : Units s y own) {v : alloc.vec.Vec Key} (mem : v ∈ y.units.val) : Keys y v.val := by
  refine ⟨?_,fun k hk => h.keys.low k (List.mem_flatMap.mpr ⟨v,mem,hk⟩)⟩
  have := (List.nodup_flatMap.mp h.once).1 v mem
  exact this.of_map _

theorem Units.cost_le (h : Units s y own) {is : List Usize} (once : is.Nodup)
    (low : ∀ i ∈ is, i.val ≤ s.regions.val.length) : cost W y is ≤ (own.map W).sum := by
  have count := h.count
  refine (picked_le _ y.units.val once fun i mem => by have := low i mem; omega).trans (le_of_eq ?_)
  rw [owned_homes h.owned,List.map_map,List.map_flatMap]
  generalize y.units.val = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append] at ih ⊢
    rw [ih]
    rfl

theorem Units.width_le (h : Units s y own) {is : List Usize} (once : is.Nodup)
    (low : ∀ i ∈ is, i.val ≤ s.regions.val.length) : width y is ≤ y.equations.val.length := by
  have count := h.count
  refine (picked_le _ y.units.val once fun i mem => by have := low i mem; omega).trans ?_
  refine le_trans (le_of_eq ?_) h.keys.few
  rw [List.length_flatMap]

/-- Reads may be added and removed while the lists of the equations stay. -/
theorem space_near (same : z.equations.val.map (fun e => (e.owner,e.own,e.link)) =
    y.equations.val.map fun e => (e.owner,e.own,e.link)) (room : Space g y M N P)
    (few : 4 * reads z + 1 ≤ Usize.max) : Space g z M N P := by
  have count : z.equations.val.length = y.equations.val.length := by simpa using congrArg List.length same
  refine ⟨fun e mem v xs read walk => ?_,room.walk,room.lists,by rw [count]; exact room.keys,few⟩
  have : (e.owner,e.own,e.link) ∈ y.equations.val.map fun e => (e.owner,e.own,e.link) := by
    rw [←same]; exact List.mem_map_of_mem mem
  obtain ⟨x,here,eq⟩ := List.mem_map.mp this
  have own : x.own = e.own := congrArg (fun p => p.2.1) eq
  exact room.own x here v xs (by rw [own]; exact read) walk

end RustM4.Configured.SourceSelecting
