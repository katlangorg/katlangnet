import Proofs.M4.SourceEnteringResult
import Proofs.M4.SourceScheduleHandles

/-! The one fact about the first analysis that the second load needs and that is not proved
here: what the passes leave of an accepted program. It is stated as the stages state their
results. Valid handles and short rows make the program readable as a whole. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage
open Host.Storage (TermAddress InRange)

/-- What the passes leave of an accepted program. Its stored handles are valid, two more
entries fit into each row, and it has every list of parameters of the loaded program. The
passes add at most 670,000,000 records, which is enough on 32 bit, or the program is small
beside the address space, which holds on 64 bit. -/
def Sound : Prop := ∀ t cap profile ops policy table l b, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → parser.parse t cap profile = .ok b.document →
    acquire t b.document profile ops policy (some table) = .ok l → passes l = .ok b → Eligible b →
      Schedule.Handles b.program ∧ (∀ v ∈ b.program.rows.val, v.val.length + 2 ≤ Usize.max) ∧
        l.program.patterns.val.length ≤ b.program.patterns.val.length ∧
          (Host.Storage.cells b.program ≤ Host.Storage.cells l.program + 670000000 ∨
            Host.Storage.cells b.program + 4000000000 ≤ Usize.max)

variable {g h : graph.Graph}

/-- The children of a stored expression can be read. -/
private theorem opened_term (good : Schedule.Handles h)
    (short : ∀ v ∈ h.rows.val, v.val.length + 2 ≤ Usize.max) {e : graph.Expression}
    (mem : e ∈ h.nodes.val) :
    (∃ es, Ownership.children h e.term = some es ∧ es.length ≤ Usize.max) ∧
      ∀ f r, e.term = .Call f r → f.val < h.nodes.val.length := by
  have large := RustM3.Driver.platform
  have row : ∀ r : graph.Rows, r.val < h.rows.val.length →
      ∃ v, h.rows.val[r.val]? = some v ∧ v.val.length + 2 ≤ Usize.max := fun r low =>
    ⟨_,List.getElem?_eq_getElem low,short _ (List.getElem_mem low)⟩
  have entry := good.terms e mem
  generalize e.term = u at entry ⊢
  cases entry with
  | hole => exact ⟨⟨_,rfl,by simp⟩,nofun⟩
  | grace => exact ⟨⟨_,rfl,by simp; omega⟩,nofun⟩
  | ordinary ok =>
    cases u with
    | Hole | Grace => exact ok.elim
    | Number | Text | Boolean | Empty | Read | Parameter | Block =>
      exact ⟨⟨_,rfl,by simp⟩,nofun⟩
    | Spread | Unary | Binary => exact ⟨⟨_,rfl,by simp; omega⟩,nofun⟩
    | Capture r | List r =>
      obtain ⟨v,at_,fit⟩ := row r ok
      refine ⟨⟨_,by rw [Ownership.children,at_]; rfl,?_⟩,nofun⟩
      simp only [List.length_map]
      omega
    | Call f r =>
      obtain ⟨v,at_,fit⟩ := row r ok.2
      refine ⟨⟨_,by rw [Ownership.children,at_]; rfl,?_⟩,?_⟩
      · simp only [Ownership.arguments,List.length_cons,List.length_map,List.length_zipIdx]
        omega
      · intro f' r' eq
        cases eq
        exact ok.1
    | Select n r =>
      obtain ⟨v,at_,fit⟩ := row r ok.2
      refine ⟨⟨_,by rw [Ownership.children,at_]; rfl,?_⟩,nofun⟩
      simp only [List.length_cons,List.length_map]
      omega
    | Dot n w s args k =>
      cases args with
      | none => exact ⟨⟨_,rfl,by simp; omega⟩,nofun⟩
      | some r =>
        obtain ⟨v,at_,fit⟩ := row r (ok.2.2.2 r rfl)
        refine ⟨⟨_,by rw [Ownership.children,at_]; rfl,?_⟩,nofun⟩
        simp only [Ownership.arguments,List.length_cons,List.length_map,List.length_zipIdx]
        omega
    | Comparison n k =>
      have at_ := List.getElem?_eq_getElem ok.2
      have fit := good.chains _ (List.getElem_mem ok.2)
      refine ⟨⟨_,by rw [Ownership.children,at_]; rfl,?_⟩,nofun⟩
      simp only [List.length_cons,List.length_map]
      omega

/-- A program with valid handles that keeps the members of the loaded one is readable. -/
theorem handled_access (old : Ownership.Edges g) (stable : Access.Placement.Stable g h)
    (listed : PropertyOwners.Listed h) (good : Schedule.Handles h)
    (short : ∀ v ∈ h.rows.val, v.val.length + 2 ≤ Usize.max)
    (lists : g.patterns.val.length ≤ h.patterns.val.length)
    (arms : ∀ a ∈ h.bodies.val, a.properties.val.length + 2 * a.arms.val.length + 4 ≤ Usize.max)
    (room : Host.Storage.cells h + 2 ≤ Usize.max) : GraphAccess h := by
  have groups : 0 < h.patterns.val.length := Nat.lt_of_lt_of_le old.groups lists
  have properties : ∀ a ∈ h.bodies.val, ∀ i ∈ a.properties.val, i.val < h.members.val.length := by
    intro a mem m hit
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp get).choose.trans_le h.bodies.property
    obtain ⟨j,at_⟩ := Lowering.address low
    obtain ⟨_,read,_⟩ := listed.2 j a (by rwa [at_]) m hit
    exact (List.getElem?_eq_some_iff.mp read).choose
  refine ⟨⟨groups,properties,by rw [listed.1]; nofun,
    ⟨by rw [List.length_nil]; omega,arms,by simp,fun v mem => ?_⟩,le_rfl,good.bodies,?_,
    fun e mem => .inl (good.terms e mem),good.rows,good.operands,?_⟩,
    fun a mem => (good.bodies a mem).1,fun a mem => (good.bodies a mem).2.1,properties,
    fun e mem => (opened_term good short mem).1,fun e mem => (opened_term good short mem).2⟩
  · have := good.chains v mem
    omega
  · rw [stable.members,stable.fixed.length]
    exact old.members
  intro ps mem p hit
  obtain ⟨data,_⟩ := good.patterns ps mem p hit
  cases shape : p.kind <;>
    simp [shape,Structural.subgroup,Structural.bare,InRange] at data ⊢ <;> assumption

end RustM4.Configured.SourceEntering
