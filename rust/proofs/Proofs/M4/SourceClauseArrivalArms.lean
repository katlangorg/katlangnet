import Proofs.M4.SourceClauseArrivalRequests

/-! A conditional arm belongs to the translated interval. Its address
is requested by a declaration, cannot be a member target and cannot be
the root or a live block of the same file. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceAdmission SourceAdmission.SourceBranches
open SourceImage.Discovery ParserRoom RowStorage Absent Absent.Bill

variable {g h : graph.Graph} {root i : graph.Instance}

def Child (g : graph.Graph) (i : graph.Instance) :=
  ∃ x ∈ g.bodies.val, x.kind = .Family ∧ ∃ b ∈ x.arms.val, b.body = i

structure OutsideArms (g : graph.Graph) : Prop where
  arms : ∀ x ∈ g.bodies.val, ∀ b ∈ x.arms.val, b.body.val < g.bodies.val.length
  members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length

theorem OutsideArms.edges (ok : Edges g) : OutsideArms g :=
  ⟨fun x hit b mem => ((ok.entries x hit).2.2.2.2.2 b mem).1,ok.members⟩

private theorem OutsideArms.not_earlier (ok : OutsideArms g) (new : g.bodies.val.length ≤ i.val) :
    i.val ∉ g.bodies.val.flatMap branches ∧ i.val ∉ destinations g := by
  constructor
  · intro hit
    obtain ⟨a,mem,x⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,seen,eq⟩ := List.mem_map.mp x
    exact Nat.not_lt_of_le new (eq ▸ ok.arms _ mem b seen)
  intro hit
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp hit
  exact Nat.not_lt_of_le new (eq ▸ ok.members p mem)

open Lowering in
theorem clause_target {unit t cap profile d} {j : graph.Instance} {x : graph.Algorithm}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (old : OutsideArms g) (empty : containsRows g 0#usize [])
    (index : Words.Indexed g.names) (count : Counted g) (fit : Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (start : lower.root (baseOf unit g) d = .ok (some root))
    (low : g.bodies.val.length ≤ j.val) (get : h.bodies.val[j.val]? = some x)
    (kind : x.kind = .Family) (b : graph.Arm) (hit : b ∈ x.arms.val) :
    g.bodies.val.length ≤ b.body.val ∧ Asked h root b.body ∧ b.body.val ∉ destinations h := by
  have high : g.bodies.val.length ≤ b.body.val :=
    source_fresh_bodies read index fit empty call j x low get (.body b.body)
      (by rw [contents,kind]; exact List.mem_append_right _ (List.mem_map_of_mem hit))
  have upper : b.body.val < g.bodies.val.length + d.tree.bodies.val.length := by
    rcases source_arm_origins read index fit call x (List.mem_of_getElem? get) b hit with
      ⟨y,mem,one⟩|⟨k,inside,addr⟩
    · exact (Nat.not_lt_of_le high (old.arms y mem b one)).elim
    rw [addr]
    exact Nat.add_lt_add_left inside.1 _
  obtain ⟨y,target,branch⟩ :=
    new_families index fit call _ _ low get kind b hit
  have unequal : j.val ≠ b.body.val := by
    intro eq
    rw [eq] at get
    cases Option.some.inj (get.symm.trans target)
    cases kind.symm.trans branch
  have after : b.body.val ∈ h.bodies.val.flatMap branches :=
    List.mem_flatMap.mpr ⟨x,List.mem_of_getElem? get,List.mem_map_of_mem hit⟩
  have nonempty := List.count_pos_iff.mpr after
  have ⟨off,away⟩ := old.not_earlier high
  have void := List.count_eq_zero_of_not_mem off
  have before := List.count_eq_zero_of_not_mem away
  obtain ⟨v,_,_,_,_,_,len,_,same,bs,unused,keep,_,run⟩ :=
    initial_keep index fit.tables fit.slots
  have pass := call
  rw [run] at pass
  obtain ⟨_,decls,done⟩ := returned pass
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at decls
  obtain ⟨_,arms⟩ := LoadedRows.tables len bs unused keep
  have prior : stock v.bodies.val.length b.body.val = 1 := ite_eq_left (by omega)
  have last : stock h.bodies.val.length b.body.val = 1 :=
    ite_eq_left (List.getElem?_eq_some_iff.mp target).choose
  let ys := (d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map (g.bodies.val.length + ·)
  have paid : Claims v h ys := source_append_claims read fit.slots.addresses decls
  have few : ys.count b.body.val ≤ 1 := by
    have bill := LoadedRows.body_cost (g := g) read b.body.val
    change stock g.bodies.val.length b.body.val + Bill.cost ys b.body.val ≤ _ at bill
    simp only [stock,ite_eq_right (Nat.not_lt.mpr high),ite_eq_left upper,Bill.cost] at bill
    omega
  have used := paid.branches b.body.val
  simp only [Bill.arms,prior,last,arms,Bill.cost] at used
  have once : (h.bodies.val.flatMap branches).count b.body.val ≤ 1 := by omega
  have no : ¬Diagonal.Self h b.body := by
    rintro ⟨a,at_,x⟩
    exact unequal (Bill.located branches once get at_ (List.mem_map_of_mem hit) x)
  have together : Diagonal.Shared v h ys := Diagonal.combined read fit.slots.addresses decls
  have joint := (together b.body no).2
  have fixed : destinations v = destinations g := by simp [destinations,same]
  simp only [Bill.members,Bill.arms,prior,last,arms,fixed,Bill.cost] at joint
  refine ⟨high,asked read clean index count fit call start
    (List.count_pos_iff.mp (show 0 < ys.count b.body.val by omega)),?_⟩
  intro mem
  have := List.count_pos_iff.mpr mem
  omega

end RustM4.Configured.SourceClauseArrival
