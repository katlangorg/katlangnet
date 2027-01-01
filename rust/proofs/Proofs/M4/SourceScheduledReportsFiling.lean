import Proofs.M4.SourceScheduledReportsPlaces
import Proofs.M4.SourceScheduledReportsSave
import Proofs.M4.SourceScheduledChecksEntered
import Proofs.M4.PlacementFrame

/-! The table of imports and the reports of the selection. An import is
filed under its unit and the walk that met it, so the table is short,
whatever the walks do. A problem is only noted. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via get_runs sub_runs iter_runs)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The imported units of a program. -/
def units (p : graph.Graph) : List Nat := p.bodies.val.filterMap fun a => a.module.map (·.val)

theorem units_length (p : graph.Graph) : (units p).length ≤ p.bodies.val.length :=
  List.length_filterMap_le ..

/-- Every entry belongs to one unit and one of the four walks. -/
def Filed (us : List Nat) (t : scope.Index graph.Site) : Prop :=
  Aligned t ∧ ∃ ks : List (Nat × Nat), ks.Nodup ∧ ks ⊆ us ×ˢ List.range 4 ∧
    t.entries.val.length = ks.length ∧
      ∀ i j : Usize, (i.val,j.val) ∈ ks → ∃ x, Entry t i j x

theorem Small.filed {us : List Nat} {t : scope.Index graph.Site} (h : Small t 0) : Filed us t :=
  ⟨h.1,[],List.nodup_nil,by simp,Nat.le_zero.mp h.2,by simp⟩

theorem Filed.few {us : List Nat} {t : scope.Index graph.Site} (h : Filed us t) :
    t.entries.val.length ≤ 4 * us.length := by
  obtain ⟨_,ks,once,inside,size,_⟩ := h
  have := (once.subperm inside).length_le
  rw [List.length_product,List.length_range] at this
  omega

theorem Filed.add {us : List Nat} {t : scope.Index graph.Site} (h : Filed us t)
    (room : 4 * us.length < Usize.max) {i j : Usize} (known : i.val ∈ us) (four : j.val < 4)
    (x : graph.Site) : scope.Index.insert t i j x ⦃ q => Filed us q.2 ⦄ := by
  have few := h.few
  obtain ⟨ok,ks,once,inside,size,keys⟩ := h
  obtain ⟨b,u,put,good,new,grown⟩ := Ownership.insert ok i j x (by omega)
  refine returns put ⟨good,?_⟩
  cases b with
  | false =>
    rw [ite_eq_right (by simp)] at grown
    rw [show u = t from grown]
    exact ⟨ks,once,inside,size,keys⟩
  | true =>
    rw [ite_eq_left rfl] at grown
    have absent : (i.val,j.val) ∉ ks := fun hit => new.mp rfl (keys i j hit)
    refine ⟨(i.val,j.val) :: ks,List.nodup_cons.mpr ⟨absent,once⟩,?_,?_,?_⟩
    · intro k hit
      rcases List.mem_cons.mp hit with rfl | old
      · exact List.mem_product.mpr ⟨known,List.mem_range.mpr four⟩
      exact inside old
    · change u.entries.val.length = _
      rw [grown.1,List.length_append,List.length_singleton,List.length_cons,size]
    intro m n hit
    rcases List.mem_cons.mp hit with same | old
    · obtain ⟨one,two⟩ := Prod.mk.inj same
      cases UScalar.eq_of_val_eq one
      cases UScalar.eq_of_val_eq two
      exact ⟨x,(grown.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
    obtain ⟨y,entry⟩ := keys m n old
    exact ⟨y,(grown.2 _ _ _).mpr (.inl entry)⟩

private theorem tour_runs (phase : reports.Phase) : reports.tour phase ⦃ i => i.val < 4 ⦄ := by
  unfold reports.tour
  cases phase <;> exact returns rfl (by decide)

/-- An import adds at most the entry of its unit and walk. -/
theorem import_runs {p : graph.Graph} {r : reports.Reports} {x : scope.Inner}
    (phase : reports.Phase) (low : x.body.val < p.bodies.val.length)
    (ok : Filed (units p) r.imports) (room : 4 * (units p).length < Usize.max) :
    reports.Reports.import r phase p x ⦃ t => Filed (units p) t.imports ⦄ := by
  have read := List.getElem?_eq_getElem low
  unfold reports.Reports.import
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  cases unit : (p.bodies.val[x.body.val]).module with
  | none => exact returns rfl ok
  | some n =>
    have known : n.val ∈ units p :=
      List.mem_filterMap.mpr ⟨_,List.getElem_mem low,by rw [unit]; rfl⟩
    cases x.site with
    | none => exact returns rfl ok
    | some edge =>
      dsimp only
      refine via (fun _ => True) ?_ fun found _ => ?_
      · split
        · quick
        unfold reports.Reports.place
        go tour_runs phase as i _
        go SourceScheduledSettlement.index_runs ok.1 _ _ as o _
        quick
      cases found with
      | none => exact returns rfl ok
      | some site =>
        dsimp only
        go tour_runs phase as i four
        go ok.add room known four site as ⟨b,u⟩ more
        exact returns rfl more

/-- A problem is noted while there is room. No import is filed. -/
theorem noted (r : reports.Reports) (phase : reports.Phase) (site : Option graph.Site)
    (why : reports.Reason) :
    reports.Reports.error r phase site why ⦃ t => t.imports = r.imports ⦄ := by
  unfold reports.Reports.error reports.Reports.record
  simp only [bind_ok,↓reduceIte,lift]
  split
  · next room =>
    obtain ⟨w,put,_⟩ := RustM2.push r.prefix
      ({ phase, site, reason := why, severity := .Error } : reports.Notice)
      (by have := r.available.hBounds; scalar_tac)
    rw [put,bind_ok]
    exact returns rfl rfl
  split
  · exact returns rfl rfl
  exact returns rfl rfl

end RustM4.Configured.SourceScheduledReports
