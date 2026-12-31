import Proofs.M4.SourceRowBalance

/-! Address accounting at an imported document. The prior graph may
already share a module through many properties. An old holder stays
at its own slot. Every new target is above all prior references. -/

namespace RustM4.SourceAdmission.SourceBranches.LoadedRows

open Aeneas.Std katlang_kernel Configured.Absent Configured.Absent.Bill
open Access.Placement (Holder)
open ParserRoom Lowering

variable {g a h : graph.Graph} {unit : graph.Unit}
  {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

private theorem previous_member (prior : Paid g) (sound : Wiring.Sound g)
    (keep : Keeps g.bodies.val h.bodies.val) (i : Nat)
    (live : Live h i) (held : Holder h i) : 0 ≤ members g i := by
  by_cases low : i < g.bodies.val.length
  · have old := List.getElem?_eq_getElem low
    have same := (keep i _ old).trans old.symm
    apply prior.references
    · unfold Live at live ⊢
      rwa [←same]
    unfold Holder at held ⊢
    rwa [←same]
  have no : i ∉ destinations g := by
    intro hit
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp hit
    exact low (eq ▸ sound.members p mem)
  simp [members,stock,low,List.count_eq_zero_of_not_mem no]

theorem carry (read : parser.parse t cap profile = .ok d)
    (prior : Paid g) (sound : Wiring.Sound g)
    (keep : Keeps g.bodies.val h.bodies.val)
    (existing : Existing g a)
    (len : a.bodies.val.length = g.bodies.val.length + d.tree.bodies.val.length)
    (same : a.members = g.members)
    (bs : Bodies (baseOf unit g) g.next_identity.val d.tree a)
    (unused : ∀ (i : Nat) s, d.tree.bodies.val[i]? = some s →
      ∃ b, a.bodies.val[g.bodies.val.length+i]? = some b ∧ Empty b)
    (stay : ∀ j, j < g.bodies.val.length → a.bodies.val[j]? = g.bodies.val[j]?)
    (sizes : Sizes g a d.tree)
    (step : Claims a h ((d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map
      (g.bodies.val.length + ·))) : Paid h := by
  obtain ⟨pairs,arms⟩ := tables len bs unused stay
  refine ⟨step.blank ?_,?_,?_,?_⟩
  · obtain ⟨v,get,empty⟩ := Option.map_eq_some_iff.mp prior.blank
    exact Option.map_eq_some_iff.mpr ⟨v,existing.rows _ _ get,empty⟩
  · intro j pos
    have old := prior.physical j pos
    have add := row_cost (g := g) read j
    have paid := step.bundles j pos
    simp only [Bill.rows,pairs,sizes.rows,List.count_append,Bill.cost,Bill.free] at old add paid ⊢
    omega
  · intro j live held
    have old := previous_member prior sound keep j live held
    have add := body_cost (g := g) read j
    have paid := step.targets j
    simp only [members,destinations,same,len] at old paid ⊢
    omega
  intro j
  have old := prior.arms j
  have add := body_cost (g := g) read j
  have paid := step.branches j
  simp only [Bill.arms,len,arms] at old paid ⊢
  omega

end RustM4.SourceAdmission.SourceBranches.LoadedRows
