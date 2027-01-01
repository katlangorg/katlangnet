import Proofs.M4.SourceWrittenSurveyFree
import Proofs.M4.SourceEnteringFallbacks

/-! Address translation keeps the parser's separation. Each appended
document brings its own interval of names set aside for dots. -/

namespace RustM4.Configured.SourceWrittenSurvey.Apart

open Aeneas.Std katlang_kernel RustM2 Lowering
open SourceScheduledResolution.Aside (Inside Children)

variable {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
  {F H R : Nat → Prop} {cap : Nat}

private theorem translated {j x e names}
    (safe : SourceScheduledResolution.Aside.Safe R d.tree)
    (same : ∀ i, H (g.nodes.val.length + i) ↔ R i)
    (bound : cap = g.nodes.val.length + d.tree.nodes.val.length)
    (move : ∀ n y, Inside R d.tree n → Edge (baseOf unit g).nodes n y → Free H cap y)
    (hit : d.tree.nodes.val[j]? = some x)
    (image : Image (baseOf unit g) t d names x.form e) :
    Form H cap (g.nodes.val.length + j) e := by
  by_cases aside : R j
  · obtain ⟨_,read,kind⟩ := safe.apart j aside
    cases Option.some.inj (read.symm.trans hit)
    rcases kind with ⟨_,kind⟩ | ⟨n,_,_,_,kind,mark,low,_⟩
    · rw [kind] at image
      cases image
      trivial
    rw [kind] at image
    cases image with
    | grace edge =>
      have key := (same n.val).mpr mark
      rw [← show _ = g.nodes.val.length + n.val from edge] at key
      exact ⟨by rw [bound,edge]; exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp low).choose _,
        iff_of_true ((same j).mpr aside) key⟩
  have fresh := mt (same j).mp aside
  have each := safe.nodes _ _ hit aside
  generalize x.form = f at each image
  cases image <;> simp only [Form,Children] at each ⊢
  case grace edge =>
    have inner := move _ _ each edge
    exact ⟨inner.1,iff_of_false fresh inner.2⟩
  case dot a _ _ b =>
    refine ⟨fresh,move _ _ each.1 a,?_⟩
    rw [b]
    exact (same _).mpr each.2
  case binary a b => exact ⟨fresh,move _ _ each.1 a,move _ _ each.2 b⟩
  all_goals first | exact fresh | exact ⟨fresh,move _ _ each (by assumption)⟩

theorem Safe.append {profile : reader.Profile} {limit} {region} (ok : Safe g F)
    (read : parser.parse t limit profile = .ok d) (index : Words.Indexed g.names)
    (fit : Lowering.Budget unit g t d) (call : lower.append unit t d g = .ok (region,h)) :
    ∃ H, Safe h H := by
  obtain ⟨R,safe⟩ := SourceScheduledResolution.Aside.parsed read
  obtain ⟨keep,_,ys,chains,pairs⟩ := Absent.appended_arrays index fit.tables call
  obtain ⟨a,old,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have growth := Absent.Growth.owners rest (by simp [enumerated]) pass
  let n := g.nodes.val.length
  let H : Nat → Prop := fun k => F k ∨ ∃ j, k = n + j ∧ R j
  have size : a.nodes.val.length = n + d.tree.nodes.val.length := sizes.nodes
  have le : n ≤ a.nodes.val.length := by omega
  have before : ∀ i, i < n → (H i ↔ F i) := by
    intro i low
    refine ⟨?_,Or.inl⟩
    rintro (yes | ⟨j,rfl,_⟩)
    · exact yes
    omega
  have after : ∀ j, H (n+j) ↔ R j := by
    intro j
    refine ⟨?_,fun mark => .inr ⟨j,rfl,mark⟩⟩
    rintro (yes | ⟨i,eq,mark⟩)
    · have : n+j < n := ok.low _ yes
      omega
    rwa [Nat.add_left_cancel eq]
  have move : ∀ x y, Inside R d.tree x → Edge (baseOf unit g).nodes x y →
      Free H a.nodes.val.length y := by
    rintro x y ⟨low,free⟩ (edge : y.val = n + x.val)
    unfold Free
    rw [edge,size]
    exact ⟨Nat.add_lt_add_left low _,mt (after _).mp free⟩
  refine ⟨H,owners rest (by simp [enumerated]) pass ⟨?_,?_,?_,?_⟩⟩
  · rintro i (old | ⟨j,rfl,aside⟩)
    · exact (ok.low _ old).trans_le le
    obtain ⟨_,hit,_⟩ := safe.apart j aside
    rw [size]
    exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp hit).choose _
  · intro i e hit
    by_cases prior : i < n
    · cases Option.some.inj ((growth.adds.preserved _ _ hit).symm.trans (keep _ _ (List.getElem?_eq_getElem prior)))
      exact (ok.nodes _ _ (List.getElem?_eq_getElem prior)).later le before ok.low prior
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have found := List.getElem?_eq_getElem (show i-n < d.tree.nodes.val.length by omega)
    obtain ⟨y,at_,image,_⟩ := data.nodes _ _ found
    change a.nodes.val[n + (i-n)]? = some y at at_
    rw [← Nat.add_sub_of_le (Nat.le_of_not_gt prior)] at hit ⊢
    cases Option.some.inj (hit.symm.trans at_)
    exact translated safe after size move found image
  · intro v mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    by_cases prior : i < g.rows.val.length
    · cases Option.some.inj (hit.symm.trans (old.rows _ _ (List.getElem?_eq_getElem prior)))
      exact fun _ seen => (ok.rows _ (List.getElem_mem prior) _ seen).later le before
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [sizes.rows] at low
    have found := List.getElem?_eq_getElem (show i-g.rows.val.length < d.tree.bundles.val.length by omega)
    obtain ⟨y,at_,rel⟩ := data.rows _ _ found
    rw [← Nat.add_sub_of_le (Nat.le_of_not_gt prior)] at hit
    cases Option.some.inj (hit.symm.trans at_)
    exact SourceImage.across rel fun _ seen _ => move _ _ (safe.rows _ (List.mem_of_getElem? found) _ seen)
  · rw [← growth.links,chains]
    intro v mem
    rcases List.mem_append.mp mem with prior | more
    · exact fun _ seen => (ok.links _ prior _ seen).later le before
    exact SourceImage.across pairs (fun _ hit _ rel =>
      SourceImage.across rel fun _ seen _ pair => move _ _ (safe.links _ hit _ seen) pair.2) _ more

end RustM4.Configured.SourceWrittenSurvey.Apart
