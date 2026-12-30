import Proofs.M4.UnloadedLinks

/-! Address bounds for the scan before the recovery slot is added.
Rebuild the routing premises on exactly the graph after prelude
installation. Appending a slot later cannot justify an earlier read. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Lowering ParserRoom Configured Configured.Absent

variable {g h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

private theorem storage (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none) :
    Host.Storage.Space v [] := by
  have change := Growth.install stage.install
  obtain ⟨low,thin⟩ := lowered_cells stage read
  have limit := Meter.document_cells read
  have wide := RustM3.Driver.platform
  simp only [CallerTables.Fits] at fit
  refine ⟨?_,?_,by simp,?_⟩
  · have := change.slots
    rw [List.length_nil]
    omega
  · intro a mem
    change fanout a + 4 ≤ Usize.max
    have := change.arms thin a mem
    omega
  rw [change.links]
  exact lowered_chains stage read (Extent.indices read)

private theorem structure_data {u : graph.Graph} {n k}
    (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (extension : Routed h u n k) (keep : Preserved h u) :
    Data u ∧ (∀ b, d.root = some b → b.val < u.bodies.val.length) := by
  have first : Sections _ t d h := ⟨stage.linked.tables,stage.linked.shells⟩
  have edges := (first.preserved keep).edges read
  constructor
  · obtain ⟨_,tables,existing,_,_,change⟩ := assembled stage read
    refine data stage.first tables existing (change.trans extension) edges ?_
    obtain ⟨_,_,again,blank,budget,_⟩ := Meter.parser_storage t cap profile
    cases Result.ok_injective (again.symm.trans read)
    cases Result.ok_injective (blank.symm.trans stage.first)
    obtain ⟨_,start,index,_⟩ := Lowering.start
    cases Result.ok_injective (start.symm.trans stage.first)
    obtain ⟨_,exactly,pairs⟩ := appended_links index budget.tables stage.appended
    rw [extension.links,exactly,List.length_eq_zero_iff.mp (offsets stage.first).links,
      List.nil_append,pairs.length_eq]
  intro id hit
  apply edges.root id hit id
  simp [Edge,baseOf,(offsets stage.first).bodies]

theorem addresses (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    Ownership.Edges v ∧ Readable v := by
  obtain ⟨safe,limit⟩ := indexed stage fit read (Extent.indices read)
  obtain ⟨l,_⟩ := loaded stage safe limit profile policy
  obtain ⟨body,lists⟩ := Wiring.formed stage read (PatternSlots.parsed read).groups
  have build := Wiring.Full.install stage.install
  have sound := build.keeps body
  have source := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  have installed := PropertyOwners.install _ _ source _ stage.install
  obtain ⟨all,root⟩ :=
    structure_data stage read (Growth.install stage.install) stage.ready.holds
  have fields : Available {l with program := v, root := d.root} :=
    ⟨all,safe,storage stage read fit,sound.blank,installed.1,root⟩
  exact ⟨Wiring.route fields sound (build.nested lists),safe⟩

theorem source_links (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    Ownership.Edges h ∧ (∀ b, d.root = some b → b.val < h.bodies.val.length) := by
  obtain ⟨safe,limit⟩ := indexed stage fit read (Extent.indices read)
  obtain ⟨l,_⟩ := loaded stage safe limit profile policy
  obtain ⟨body,lists⟩ := Wiring.formed stage read (PatternSlots.parsed read).groups
  have source := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  obtain ⟨_,tab,change⟩ := before_members stage read
  have before := (change.holds (tab.safe (offsets stage.first) (Extent.indices read))).readable source
  have keep : Preserved h h := ⟨fun _ _ => id,fun _ _ => id,fun _ _ => id,
    fun _ _ => id,fun _ _ => id,fun _ _ => id,.refl _,rfl⟩
  obtain ⟨all,root⟩ := structure_data stage read (.refl h) keep
  have room : Host.Storage.Space h [] := by
    obtain ⟨low,thin⟩ := lowered_cells stage read
    have := Meter.document_cells read
    have width := RustM3.Driver.platform
    refine ⟨?_,?_,by simp,lowered_chains stage read (Extent.indices read)⟩
    · rw [List.length_nil]
      omega
    intro a hit
    change fanout a + 4 ≤ Usize.max
    have := thin a hit
    omega
  have fields : Available {l with program := h, root := d.root} :=
    ⟨all,before,room,body.blank,source.1,root⟩
  exact ⟨Wiring.route fields body lists,root⟩

end RustM4.SourceImage.Discovery
