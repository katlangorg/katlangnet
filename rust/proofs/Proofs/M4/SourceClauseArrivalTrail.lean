import Proofs.M4.SourceClauseArrivalRoots

/-! Edits of the second loader. The fuel records the remaining storage allowance,
shared between all the dependencies. Each splice is at a site outside the
accepted tables. The body table may change in place when a flag is set. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel
open SourceEntering SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

/-- The changes that the loader can make, including the parse and lowering
evidence for each document. The first state already contains the copy. -/
inductive Trail (source a : graph.Graph) : graph.Graph → Nat → Prop where
  | start {g item n x p} : First source a g item → Words.Embeds g.names n →
      g.bodies.val[item.body.val]? = some x → p ≤ 3187751280 →
      Trail source a (opened {g with names := n} item x) p
  | spend {g p q} : Trail source a g p → q ≤ p → Trail source a g q
  | words {g p n} : Trail source a g p → Words.Embeds g.names n → Trail source a {g with names := n} p
  | mark {g h p id unit} : Trail source a g p → Marked g h id unit → Trail source a h p
  | splice {g h p id x} : Trail source a g p → Outside a x → LoadedRows.Unassigned g id →
      Replacement g h x.node x.holder id → Trail source a h p
  | append {g h} {p q : Nat} {t cap profile d unit} : Trail source a g p → GraphAccess g → Stored g →
      parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
      Words.Indexed g.names → Lowering.Budget unit g t d →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      Preserved g h → q + 380 * t.val.length + 301 ≤ p → Trail source a h q

variable {source a g h : graph.Graph} {p q : Nat} {x : modules.discover.Load}

theorem Trail.flags {ps} (trail : Trail source a g p) (edit : SourceImage.Flags g ps h) :
    Trail source a h p := by
  induction edit with
  | none => exact trail
  | next step _ ih => exact ih (trail.mark step)

private theorem more_words {n m} (inc : Words.Embeds n m) :
    n.words.val.length ≤ m.words.val.length :=
  (prior% SourceScheduledTablesWords Configured.SourceScheduledTables.embedded) inc

private theorem kept (old : Extends a g) (stay : Preserved g h) : Extends a h := by
  obtain ⟨nodes,members,bodies,_,_,patterns,names,_⟩ := stay
  refine ⟨fun i x read => nodes i x (old.nodes _ _ read),
    fun i x read => members i x (old.members _ _ read),
    fun i x read => patterns i x (old.patterns _ _ read),?_,old.words.trans (more_words names)⟩
  intro i x read
  obtain ⟨y,at_,arms⟩ := old.bodies i x read
  exact ⟨y,bodies _ _ at_,arms⟩

private theorem tagged {id unit} (old : Extends a g) (edit : Marked g h id unit) :
    Extends a h := by
  obtain ⟨b,bs,read,rfl,set⟩ := edit
  refine ⟨old.nodes,old.members,old.patterns,?_,old.words⟩
  intro i x at_
  obtain ⟨y,place,same⟩ := old.bodies i x at_
  change ∃ z, bs.val[i]? = some z ∧ z.arms = x.arms
  rw [set]
  by_cases eq : id.val = i
  · subst i
    cases Option.some.inj (read.symm.trans place)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
    cases unit <;> exact ⟨_,rfl,same⟩
  rw [List.getElem?_set_ne eq]
  exact ⟨y,place,same⟩

private theorem spliced {id} (old : Extends a g) (fresh : Outside a x)
    (edit : Replacement g h x.node x.holder id) : Extends a h := by
  cases sel : x.holder with
  | none =>
    rw [sel] at edit
    obtain ⟨_,ns,_,rfl,set⟩ := edit
    refine ⟨?_,old.members,old.patterns,old.bodies,old.words⟩
    intro i e read
    have low := (List.getElem?_eq_some_iff.mp read).choose.trans_le fresh.node
    change ns.val[i]? = some e
    rw [set,List.getElem?_set_ne (Nat.ne_of_gt low)]
    exact old.nodes _ _ read
  | some m =>
    rw [sel] at edit
    obtain ⟨_,ms,_,rfl,set⟩ := edit
    refine ⟨old.nodes,?_,old.patterns,old.bodies,old.words⟩
    intro i e read
    have low := (List.getElem?_eq_some_iff.mp read).choose.trans_le (fresh.member m sel)
    change ms.val[i]? = some e
    rw [set,List.getElem?_set_ne (Nat.ne_of_gt low)]
    exact old.members _ _ read

theorem Trail.keeps (trail : Trail source a g p) : Extends a g := by
  induction trail with
  | start first names _ _ =>
    exact kept ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,
      fun _ y h => ⟨y,h,rfl⟩,le_rfl⟩ (first.opened_keep names)
  | spend _ _ ih => exact ih
  | words _ names ih => exact ⟨ih.nodes,ih.members,ih.patterns,ih.bodies,
      ih.words.trans (more_words names)⟩
  | mark _ edit ih => exact tagged ih edit
  | splice _ site _ edit ih => exact spliced ih site edit
  | append _ _ _ _ _ _ _ _ stay _ ih => exact kept ih stay

theorem Trail.grows (trail : Trail source a g p) :
    a.nodes.val.length ≤ g.nodes.val.length ∧ a.members.val.length ≤ g.members.val.length := by
  have more := (prior% SourceEnteringRested Configured.SourceEntering.Extends.size) trail.keeps
  exact ⟨more.1,more.2.1⟩

open Configured.Absent Lowering in
private theorem append_size {t cap profile d unit}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Absent.size h ≤ Absent.size g + 380 * t.val.length + 296 := by
  obtain ⟨mid,_,_,_,_,_,len,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,members,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have bound := (Growth.owners rest (by simp [enumerated]) members).fits
  have cost := region_rate _ _ _ _ read clean
  have := sizes.nodes
  unfold volume at cost
  unfold Absent.size at bound ⊢
  omega

/-- Count the old nodes once on both sides. A child pays for three
positions per body, even when the previous arena contained many nodes. -/
theorem Trail.size (trail : Trail source a g p) :
    Absent.size g + p ≤ a.nodes.val.length + 4093720944 := by
  induction trail with
  | @start base item n x p first _ _ small =>
    change 3 * (Lowering.put {base with names := n} item.body
      {x with pending := false}).bodies.val.length + base.nodes.val.length + p ≤ _
    rw [Lowering.put_length]
    change 3 * base.bodies.val.length + base.nodes.val.length + p ≤ _
    have := first.few
    have := first.nodes
    omega
  | spend _ _ ih => omega
  | words _ _ ih => exact ih
  | mark _ edit ih =>
    obtain ⟨_,_,_,rfl,set⟩ := edit
    simpa only [Absent.size,set,List.length_set] using ih
  | @splice _ _ _ _ x _ _ _ edit ih =>
    cases sel : x.holder with
    | none =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,set⟩ := edit
      simpa only [Absent.size,set,List.length_set] using ih
    | some m =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,_⟩ := edit
      exact ih
  | append _ _ _ read clean index fit call _ _ ih =>
    have := append_size read clean index fit call
    omega

theorem Trail.bodies (trail : Trail source a g p) : 2 * g.bodies.val.length ≤ Usize.max := by
  have := RustM3.Driver.platform
  have := trail.grows.1
  have size := trail.size
  unfold Absent.size at size
  omega

end RustM4.Configured.SourceClauseArrival
