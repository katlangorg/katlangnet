import Proofs.M4.SourceLoadStart
import Proofs.M4.SourceExtendedScan

/-! Initial work refers to records of the lowered document. Native
installation and resource names cannot introduce a second route to
an existing source record in the selected traversal. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open Configured Configured.Absent ParserRoom

theorem root_tables {t cap profile ops table d g h p v root names}
    (fit : CallerTables.Fits ops (some table))
    (read : parser.parse t cap profile = .ok d)
    (stage : Initial t d ops g h p v) (hit : d.root = some root)
    (embed : Words.Embeds v.names names) :
    Ownership.Edges h ∧ Readable h ∧ root.val < h.bodies.val.length ∧
      SourceImage.Preserved h {v with names} := by
  let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
  have data := Unloaded.without_resources fit
  obtain ⟨links,inside⟩ := source_links stage read data policy
  obtain ⟨_,tab,change⟩ := before_members stage read
  have members := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  have source := (change.holds (tab.safe (offsets stage.first) (Extent.indices read))).readable members
  obtain ⟨nodes,fields,bodies,pairs,rows,patterns,words,levels⟩ := stage.ready.holds
  have keep : SourceImage.Preserved h {v with names} :=
    ⟨nodes,fields,bodies,pairs,rows,patterns,fun k w stored => embed k w (words k w stored),levels⟩
  exact ⟨links,source,inside _ hit,keep⟩

theorem root_scan {t cap profile ops table d g h p v root names}
    (fit : CallerTables.Fits ops (some table))
    (read : parser.parse t cap profile = .ok d) (one : Separated t d)
    (stage : Initial t d ops g h p v) (hit : d.root = some root)
    (embed : Words.Embeds v.names names) :
    Discovery.Region g {v with names} root ∧ root.val < v.bodies.val.length ∧
      ∀ n : graph.Node, Needed {v with names} root (.row n) → n.val < h.nodes.val.length := by
  obtain ⟨links,source,inside,keep⟩ := root_tables fit read stage hit embed
  obtain ⟨before,after⟩ :=
    addresses stage read (Unloaded.without_resources fit) ⟨budget.MAX_BYTES,none⟩
  obtain ⟨single,earlier⟩ := source_extended_scan links source inside
    (one _ hit _ _ stage.first stage.appended) keep
  have bound := keep.2.2.1 _ _ (List.getElem?_eq_getElem inside)
  refine ⟨⟨Unloaded.extended embed before,Unloaded.readable after names,single,?_⟩,
    (List.getElem?_eq_some_iff.mp bound).choose,earlier⟩
  intro j _
  cases j <;> simp [Since,(offsets stage.first).nodes,(offsets stage.first).bodies]

theorem root_regions : RootRegions := by
  intro t cap profile ops table fit d read one g h p v stage root hit names embed
  obtain ⟨region,inside,_⟩ := root_scan fit read one stage hit embed
  exact ⟨region,inside⟩

end RustM4.SourceAdmission.SourceBranches
