import Proofs.M4.PostedResult

/-! The declarations used by provider lookup are frozen at the end
of the census. The solver can add providers and answers but cannot
change which declarations the two-sided search uses. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t x y : Facts} {id : graph.Instance}

def Listed (f : Facts) : Prop :=
  ∀ (i : graph.Instance) a, f.summaries.val[i.val]? = some a →
    (a.providers.val.map Provider.key).Nodup ∧
    ∀ k ∈ a.providers.val.map Provider.key, Entry f.offers.provided i k ()

structure Retained (base out : Facts) : Prop where
  declaring : out.offers.declaring = base.offers.declaring
  offered : out.offered = base.offered
  recovered : out.recovered = base.recovered
  candidates : out.candidates = base.candidates
  branches : out.branch_names = base.branch_names
  posted : ∀ i j, Entry base.offers.provided i j () → Entry out.offers.provided i j ()
  listed : Listed base → Listed out

theorem Retained.refl (f : Facts) : Retained f f :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ h => h,fun h => h⟩

theorem Retained.trans (h : Retained f x) (next : Retained x y) : Retained f y :=
  ⟨next.declaring.trans h.declaring,next.offered.trans h.offered,
    next.recovered.trans h.recovered,next.candidates.trans h.candidates,
    next.branches.trans h.branches,fun i j e => next.posted _ _ (h.posted i j e),
    fun l => next.listed (h.listed l)⟩

theorem Refreshed.retained (h : Refreshed f id t) : Retained f t := by
  obtain ⟨a,atId,unique,pairs,other⟩ := h.display
  have posted : ∀ i j, Entry f.offers.provided i j () → Entry t.offers.provided i j () :=
    fun i j e => (pairs i j).mpr (.inl e)
  refine ⟨by rw [h.shape],by rw [h.shape],by rw [h.shape],by rw [h.shape],by rw [h.shape],
    posted,?_⟩
  intro prior i b read
  by_cases eq : i.val = id.val
  · have same := UScalar.eq_of_val_eq eq
    subst i
    cases Option.some.inj (read.symm.trans atId)
    exact ⟨unique,fun j entry => (pairs _ _).mpr (.inr ⟨rfl,entry⟩)⟩
  rw [other _ eq] at read
  obtain ⟨once,old⟩ := prior i b read
  exact ⟨once,fun j entry => posted _ _ (old j entry)⟩

theorem Retained.edit {i a back} (step : Facts.edit f i = .ok (a,back))
    (v : Summary) (same : v.providers = a.providers) : Retained f (back v) := by
  obtain ⟨get,eq⟩ := edited step v
  have low := (List.getElem?_eq_some_iff.mp get).choose
  rw [eq]
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ h => h,?_⟩
  intro prior j b read
  change (RustM3.write f.summaries i v).val[j.val]? = some b at read
  rw [RustM3.write_val] at read
  by_cases equal : i.val = j.val
  · have e := UScalar.eq_of_val_eq equal
    subst j
    simp [low] at read
    subst b
    rw [same]
    exact prior i a get
  rw [List.getElem?_set_ne equal] at read
  exact prior j b read

end RustM4.Lookup.Census
