import Proofs.M4.SourceOpenPaths
import Proofs.M4.SourceRawPaths

/-! Normalizing an open can discard an invalid operand. A surviving
path still comes from the original node. A clean open keeps every
path to a declaring body. -/

namespace RustM4.SourceAdmission.SourceBranches.Contains

open Aeneas.Std katlang_kernel

theorem normalize {p q : parser.Parser} {n i : raw.Node} {b : raw.Body}
    (call : parser.declarations.opens.Parser.normalize_open p n = .ok (i,q)) :
    (Contains q.tree b (.row i) → Contains q.tree b (.row n)) ∧
      (ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input) →
        Contains q.tree b (.row n) → Contains q.tree b (.row i)) :=
  source_open_paths call (fun k => Contains q.tree b (.row k))
    (fun _ _ _ _ _ _ => receiver) (fun _ _ _ _ _ => only_receiver) (fun _ _ _ _ => marked)

end RustM4.SourceAdmission.SourceBranches.Contains
