import Proofs.M4.SourceHolderSuffix
import Proofs.M4.SourceScanAddress

/-! The root belongs to the free scopes of its source document.
The prelude is installed after this translation, before any loader step. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel Lowering SourceImage

variable {g h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

theorem initial (built : Appends) (read : parser.parse t cap profile = .ok d)
    (stage : Initial t d ops g h p v) (native : Suffix h v) :
    Located v d.root := by
  obtain ⟨index,budget⟩ := root_budget read stage.first
  have zero := ParserRoom.offsets stage.first
  have nodes := List.length_eq_zero_iff.mp zero.nodes
  have bodies := List.length_eq_zero_iff.mp zero.bodies
  have members := List.length_eq_zero_iff.mp zero.members
  have blank : Sites g := by
    constructor
    · intro i p written
      obtain ⟨_,m,hit,_⟩ := written
      simp [members] at hit
    · simp [bodies]
    · simp [nodes]
  have prior : Earlier g h := by
    constructor <;> simp [Keeps,members,bodies,nodes]
  have sit := blank.lowered built prior read index budget stage.appended
  refine Located.extend ⟨sit,?_⟩ stage.ready.holds.2.2.1 stage.ready.holds.2.1 native
  intro i hit
  have edge : Edge (baseOf 0#usize g).bodies i i := by simp [Edge,baseOf,bodies]
  obtain ⟨b,get,free⟩ := source_free_holder index budget stage.appended
    ((ParserRoom.Shells.links read).2 i hit) edge
  exact ⟨(List.getElem?_eq_some_iff.mp get).choose,by simp [Access.Placement.Holder,get,free]⟩

end RustM4.SourceAdmission.SourceBranches.Placement
