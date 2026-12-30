import Proofs.M4.SourceDocumentLoad
import Proofs.M4.SourceMemberOwner

/-! A holder comes from an actual declaring scope. Separate the
path to that scope from the member loops that publish the handle.
Only a source scope with a nonempty property list is needed. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

def ScopePaths :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ unit, ∀ g h : graph.Graph, Words.Indexed g.names → Lowering.Budget unit g t d →
      lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
      ∀ root, lower.root (Lowering.baseOf unit g) d = .ok (some root) →
      ∀ (i : raw.Body) s, d.tree.bodies.val[i.val]? = some s →
        ∀ j a, Lowering.Edge (Lowering.baseOf unit g).bodies i j →
          h.bodies.val[j.val]? = some a → a.properties.val ≠ [] → Needed h root (.body j)

theorem document_owners (paths : ScopePaths) : DocumentOwners := by
  intro t cap profile d read clean unit g h index fit call root atRoot n m fresh _ _ held
  obtain ⟨p,_,_,_,_,get,_⟩ := held
  obtain ⟨i,s,a,rawAt,edge,hit,kind,listed⟩ := source_member_owner index fit call m p fresh get
  have visit := paths _ _ _ _ read clean unit g h index fit call root atRoot
    i s rawAt p.owner a edge hit (List.ne_nil_of_mem listed)
  exact ⟨p.owner,a,visit,hit,kind,listed⟩

end RustM4.SourceAdmission.SourceBranches
