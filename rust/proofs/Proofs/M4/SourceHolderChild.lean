import Proofs.M4.SourceHolderVisit

/-! The holder test reduces to finding an owner of a reachable
source row before tagging or installing the native namespace.
The graph traversal itself only needs the owner at scan time. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

/-- Only original rows with a holder in the newly added member
suffix matter. Both addresses refer to this document. -/
def DocumentOwners :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ unit, ∀ g h : graph.Graph, Words.Indexed g.names → Lowering.Budget unit g t d →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      ∀ root, lower.root (Lowering.baseOf unit g) d = .ok (some root) →
      ∀ (n : graph.Node) (m : graph.Member), g.members.val.length ≤ m.val →
        SourceImage.Address (Lowering.baseOf unit g) d n → Needed h root (.row n) →
        SourceImage.Holds h n m → SeenMember h root m

/-- The append at either loader entry comes with a proof relating
the raw document to its physical rows and members. -/
def LinkedOwners :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ unit, ∀ g h : graph.Graph, Words.Indexed g.names → Lowering.Budget unit g t d →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      CoreView.Linked (Lowering.baseOf unit g) t d h →
      ∀ root, lower.root (Lowering.baseOf unit g) d = .ok (some root) →
      ∀ (n : graph.Node) (m : graph.Member), g.members.val.length ≤ m.val →
        SourceImage.Address (Lowering.baseOf unit g) d n → Needed h root (.row n) →
        SourceImage.Holds h n m → SeenMember h root m

theorem DocumentOwners.linked (owners : DocumentOwners) : LinkedOwners := by
  intro t cap profile d read clean unit g h index fit call _
  exact owners t cap profile d read clean unit g h index fit call

def CollectHolders :=
  ∀ g : graph.Graph, ∀ root key xs, Ownership.Edges g → Configured.Absent.Readable g →
    Single g root → modules.discover.sites g key (Imported.start root) = .ok xs →
    ∀ x ∈ xs.val, ∀ url, x.form = .Static url →
      ∀ m, SourceImage.Holds g x.node m → SeenMember g root m → x.holder = some m

theorem child_linked (owners : LinkedOwners) (collect : CollectHolders) :
    ChildScanSites := by
  intro g _ index cap profile s read clean unit fit arena root a left put region key xs scan
    x mem url fixed m fresh held
  have visit := (source_site_reachable region.edges region.readable scan x mem).1
  have whereAt := scan_address (v := tag arena unit root a) index fit
    put.appended.1 (Lowering.Keeps.refl _) region (fun _ _ high => high) scan x mem url fixed
  have seen := owners _ _ _ _ read clean unit g arena index fit put.appended.1 put.linked
    root put.appended.2.2.2 x.node m fresh whereAt (seen_before_tag put.tagged visit)
    (holder_before_mark put.tagged held)
  exact collect _ _ _ _ region.edges region.readable region.single scan x mem url fixed
    m held (seen.mark put.tagged)

theorem child_holders (owners : DocumentOwners) (collect : CollectHolders) :
    ChildScanSites :=
  child_linked owners.linked collect

end RustM4.SourceAdmission.SourceBranches
