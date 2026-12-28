import Relations.M4.Coherence
import Relations.M4.DeclarationOrder

/-! Space for the declaration pass counts the registered views and
every property slot of the original bodies, including unreachable
ones. A body handle is always supplied by the host. A registered
view is addressable only via its level. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel

structure ScanSpace (s : host.Submission) : Prop where
  vertices : 2 * (Storage.cells s.arena + 2 * s.parents.val.length) + 2 ≤ Usize.max
  names : Admit.Walk.total s.arena + Registration.count s.parents.val ≤ Usize.max

/-- The tables of the admission passes fit in memory. Every bound counts
records or list entries of the submission, so each grows linearly with it. -/
structure Compact (s : host.Submission) : Prop where
  registration : Registration.Fits s.arena s.access s.parents.val
  layout : Storage.Space s.arena s.parents.val
  tokens : WordSpace s
  scan : ScanSpace s

def Submitted (n : Nat) : Structural.Part → Prop
  | .Body i => i.val < n
  | _ => True

def PrivateViews (g : graph.Graph) (count : Nat) : Prop :=
  ∀ (k : Nat) l, g.levels.val[k]? = some l → l.view.val = count + k ∧
    ∃ a, g.bodies.val[l.view.val]? = some a ∧ a.kind = .Written

end RustM4.Host
