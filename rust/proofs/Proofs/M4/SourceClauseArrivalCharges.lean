import Proofs.M4.SourceClauseArrivalMembers
import Proofs.M4.SourceClauseArrivalLower

/-! Address intervals allocated by an append. A physical row and a
member target can each be used once in the new interval. The older
graph can have several references to a single module root. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.PropertyOwners
open Absent Absent.Bill RowStorage
open Lowering (initial_keep baseOf)

variable {source a g h : graph.Graph} {p : Nat}

theorem Trail.distinct (trail : Trail source a g p) : PropertyOwners.Distinct g := by
  induction trail with
  | @start base item n x _ first _ get _ =>
    intro i y hit
    change (RustM3.write base.bodies item.body {x with pending := false}).val[i.val]? =
      some y at hit
    rw [RustM3.write_val] at hit
    by_cases same : item.body.val = i.val
    · rw [← same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose] at hit
      cases Option.some.inj hit
      exact first.distinct item.body x get
    rw [List.getElem?_set_ne same] at hit
    exact first.distinct i y hit
  | words _ _ ih | spend _ _ ih => exact ih
  | mark _ edit ih =>
    exact (prior% SourceLoadedSlots SourceAdmission.SourceBranches.LoadedSlots.mark) ih edit
  | splice _ _ _ edit ih =>
    exact (prior% SourceLoadedSlots SourceAdmission.SourceBranches.LoadedSlots.splice) ih edit
  | @append base _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ call _ _ ih =>
    exact (Tracking.append (base := base) _ _ _ _ ⟨stored.members,id⟩ _ call).2 ih

def interval (m n : Nat) := (List.range n).drop m

theorem in_interval {i m n : Nat} : i ∈ interval m n ↔ m ≤ i ∧ i < n := by
  rw [List.mem_iff_getElem]
  simp only [interval,List.length_drop,List.length_range,List.getElem_drop,List.getElem_range]
  constructor
  · rintro ⟨j,lt,rfl⟩
    omega
  intro hit
  exact ⟨i - m,by omega,by omega⟩

private theorem limited {xs : List Nat} {m n : Nat}
    (paid : ∀ i ∈ xs, stock m i + xs.count i ≤ stock n i) :
    xs.Subperm (interval m n) := by
  have limits : ∀ i ∈ xs, xs.count i ≤ 1 ∧ m ≤ i ∧ i < n := by
    intro i hit
    have := List.count_pos_iff.mpr hit
    have bill := paid i hit
    unfold stock at bill
    split_ifs at bill <;> omega
  apply List.Nodup.subperm
  · apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases hit : i ∈ xs
    · exact (limits i hit).1
    simp [List.count_eq_zero_of_not_mem hit]
  exact fun i hit => in_interval.mpr (limits i hit).2

structure Portion (g h : graph.Graph) (xs : List graph.Algorithm) : Prop where
  rows : ∀ i, 0 < i → stock g.rows.val.length i + (xs.flatMap pair).count i ≤
    stock h.rows.val.length i
  arms : (xs.flatMap branches).Subperm (interval g.bodies.val.length h.bodies.val.length)
  targets : ∀ i, g.bodies.val.length ≤ i → (destinations h).count i ≤ 1
  blank : Blank h
  fresh : ∀ x ∈ xs, LocalBody g h x
  once : (xs.flatMap (·.properties.val)).Nodup

theorem charged {t cap profile d unit} (read : parser.parse t cap profile = .ok d)
    (access : GraphAccess g) (stored : SourceEntering.Stored g)
    (distinct : PropertyOwners.Distinct h)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (stay : Preserved g h) :
    ∃ xs, g.bodies.val ++ xs = h.bodies.val ∧ Portion g h xs := by
  have listed : Listed h := (Tracking.append (base := g) _ _ _ _ ⟨stored.members,id⟩ _ call).1
  have fresh := fresh_append read access stored index fit call
  obtain ⟨xs,eq⟩ := List.prefix_iff_getElem?.mpr fun i low =>
    stay.2.2.1 i _ (List.getElem?_eq_getElem low)
  obtain ⟨v,existing,_,_,_,_,len,_,same,bs,unused,keep,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have step : Claims v h ((d.tree.bodies.val.flatMap (ParserRoom.Bundles.addresses d.tree)).map
      (g.bodies.val.length + ·)) := source_append_claims read fit.slots.addresses pass
  obtain ⟨pairs,arms⟩ := LoadedRows.tables len bs unused keep
  refine ⟨xs,eq,?_,?_,?_,?_,?_,?_⟩
  · intro j pos
    have add := LoadedRows.row_cost (g := g) read j
    unfold Bill.cost at add
    have paid := step.bundles j pos
    simp only [Bill.rows,pairs,sizes.rows,List.count_append,Bill.free,←eq,List.flatMap_append]
      at paid
    omega
  · apply limited
    intro j _
    have add := LoadedRows.body_cost (g := g) read j
    have paid := step.branches j
    simp only [Bill.arms,len,arms,←eq,List.flatMap_append,List.count_append] at paid
    rw [←eq]
    omega
  · intro j low
    have no : j ∉ destinations g := by
      intro hit
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hit
      exact Nat.not_lt_of_le low (access.edges.members z mem)
    have add := LoadedRows.body_cost (g := g) read j
    have paid := step.targets j
    simp only [Bill.members,destinations,same,len] at paid
    have zero := List.count_eq_zero_of_not_mem no
    unfold destinations at zero ⊢
    unfold stock at paid add
    split_ifs at * <;> omega
  · obtain ⟨z,get,empty⟩ := stored.empty
    exact Option.map_eq_some_iff.mpr ⟨z,stay.2.2.2.2.1 _ _ get,by simp [empty]⟩
  · intro x mem
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    have hit : h.bodies.val[g.bodies.val.length+j]? = some x := by
      rw [←eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact get
    obtain ⟨i,e⟩ := Lowering.address
      ((List.getElem?_eq_some_iff.mp hit).choose.trans_le h.bodies.property)
    exact fresh i x (by omega) (by rwa [e])
  have one := Bill.properties listed distinct
  rw [←eq,List.flatMap_append,List.nodup_append] at one
  exact one.2.1

variable {xs : List graph.Algorithm}

theorem Portion.owned (pay : Portion g h xs) :
    (xs.flatMap (RowStorage.owned h)).Subperm (interval g.rows.val.length h.rows.val.length) := by
  apply limited
  intro i hit
  have pos : 0 < i := by
    obtain ⟨x,_,part⟩ := List.mem_flatMap.mp hit
    have nonzero : ∀ r, i ∈ used h r → 0 < i := by
      intro r use
      unfold used at use
      split at use
      · cases use
      rename_i nonempty
      have := List.mem_singleton.mp use
      by_contra absent
      have zero : r.val = 0 := by omega
      apply nonempty
      have blank := pay.blank
      simp only [Blank] at blank
      simp [rowWidth,zero,blank]
    rcases List.mem_append.mp part with one|two
    · exact nonzero _ one
    exact nonzero _ two
  have raw := (prior% BillSeparate Configured.Absent.Bill.raw_count) h xs i
  have := pay.rows i pos
  omega

private def dest (h : graph.Graph) (m : graph.Member) :=
  ((h.members.val[m.val]?).map (·.body.val)).getD 0

private theorem target (pay : Portion g h xs) {m : graph.Member}
    (mem : m ∈ xs.flatMap (·.properties.val)) :
    ∃ z, h.members.val[m.val]? = some z ∧ z.body.val = dest h m ∧
      g.bodies.val.length ≤ z.body.val := by
  obtain ⟨x,hit,use⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,get,low⟩ := (pay.fresh x hit).members m use
  exact ⟨z,get,by simp [dest,get],low⟩

private theorem Portion.unique (pay : Portion g h xs) :
    ((xs.flatMap (·.properties.val)).map (dest h)).Nodup := by
  apply pay.once.map_on
  intro m left n right eq
  obtain ⟨u,get,one,low⟩ := target pay left
  obtain ⟨v,read,two,_⟩ := target pay right
  have few := pay.targets _ low
  rw [destinations,(prior% BillSeparate Configured.Absent.Bill.target_list)] at few
  exact UScalar.eq_of_val_eq
    (located (fun t : graph.Property => [t.body.val]) few get read
      (List.mem_singleton_self _) (List.mem_singleton.mpr (one.trans (eq.trans two.symm))))

theorem part_sum {α : Type} (f : α → Nat) (ys : List α) {ids : List Nat} {n : Nat}
    (pay : ids.Subperm (interval n ys.length)) :
    total (fun i => (ys[i]?.map f).getD 0) ids ≤ total f (ys.drop n) := by
  have whole : (List.range ys.length).map (fun i => (ys[i]?.map f).getD 0) = ys.map f := by
    apply List.ext_getElem
    · simp
    intro j hj _
    have low : j < ys.length := by simpa using hj
    simp [List.getElem?_eq_getElem low]
  apply (subcost pay _).trans
  simp only [total,interval,List.map_drop,whole,le_refl]

theorem Portion.held (pay : Portion g h xs) (eq : g.bodies.val ++ xs = h.bodies.val) :
    total (lengthAt h) (xs.flatMap (spliced h)) ≤
      total (lengthAt h) (xs.flatMap (RowStorage.owned h)) := by
  let ms := xs.flatMap (·.properties.val)
  let width := fun x : graph.Algorithm => rowWidth h x.output
  let obj := fun i : Nat => (h.bodies.val[i]?.map width).getD 0
  have price : total (fromHolder h) ms ≤ total obj (ms.map (dest h)) := by
    simp only [total,List.map_map]
    apply List.sum_le_sum
    intro m hit
    obtain ⟨z,get,one,_⟩ := target pay hit
    simp only [fromHolder,get,Function.comp_apply,obj,←one]
    cases h.bodies.val[z.body.val]? with
    | none => exact le_rfl
    | some x =>
      simp only [Option.map_some,Option.getD_some,width]
      split <;> omega
  have fit : ((ms.map (dest h)).filter fun i => decide (i < h.bodies.val.length)).Subperm
      (interval g.bodies.val.length h.bodies.val.length) := by
    apply (pay.unique.filter _).subperm
    intro i mem
    obtain ⟨entry,low⟩ := List.mem_filter.mp mem
    obtain ⟨m,hit,rfl⟩ := List.mem_map.mp entry
    obtain ⟨_,_,one,high⟩ := target pay hit
    exact in_interval.mpr ⟨one ▸ high,of_decide_eq_true low⟩
  have dropZero : ∀ ys, total obj (List.filter (fun i => decide (i < h.bodies.val.length)) ys) =
      total obj ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      by_cases small : i < h.bodies.val.length
      · simp [total] at ih
        simp [total,small,ih]
      have zero : obj i = 0 := by simp [obj,List.getElem?_eq_none (Nat.le_of_not_gt small)]
      simp [total] at ih
      simp [total,small,ih,zero]
  have bounded := part_sum width h.bodies.val fit
  have rem : h.bodies.val.drop g.bodies.val.length = xs := by rw [←eq]; simp
  rw [rem,dropZero] at bounded
  unfold spliced
  rw [←List.flatMap_assoc,(prior% ScopeRowBill Ownership.RowStorage.rights)]
  refine (price.trans bounded).trans ?_
  clear price bounded fit pay eq rem
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,RowStorage.owned,
      (prior% ScopeRowBill Ownership.RowStorage.join),
      (prior% ScopeRowBill Ownership.RowStorage.join),used_width,used_width]
    simp only [total,List.map_cons,List.sum_cons,width] at ih ⊢
    omega

end RustM4.Configured.SourceClauseArrival
