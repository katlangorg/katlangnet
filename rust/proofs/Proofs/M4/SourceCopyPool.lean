import Proofs.M4.SourceDiscoveryImage
import Proofs.M4.SourceCopyCosts

/-! Discovery omits the fallback operand of a dot. Copying needs
that operand too. Extra occurrences supplied with each record can
pay for the additional visits and their own children. This count
uses positions, so no uniqueness assumption on a handle is needed. -/

namespace RustM4.Clauses.CopyWalk.Pool

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceAdmission.SourceBranches.Expansion

def bodies : Job → List graph.Instance
  | .body i => [i]
  | _ => []

def nodes : Job → List graph.Node
  | .row i => [i]
  | _ => []

variable {rs : List Record} {xs : List Job}
  {roots : graph.Instance → List graph.Node}
  {children : graph.Node → List graph.Node}
  {extra : Job → List graph.Node}

def Pays (roots : graph.Instance → List graph.Node)
    (children : graph.Node → List graph.Node) (extra : Job → List graph.Node) (r : Record) :=
  ((bodies r.head).flatMap roots ++
    (nodes r.head ++ extra r.head).flatMap children).Perm
      (r.below.flatMap nodes ++ extra r.head)

private theorem paid (valid : ∀ r ∈ rs, Pays roots children extra r) :
    (((rs.map Record.head).flatMap bodies).flatMap roots ++
      ((rs.map Record.head).flatMap (fun j => nodes j ++ extra j)).flatMap children).Perm
        ((rs.flatMap Record.below).flatMap nodes ++ (rs.map Record.head).flatMap extra) := by
  induction rs with
  | nil => exact List.Perm.refl _
  | cons r rs ih =>
    have step := valid r List.mem_cons_self
    rw [Pays,List.flatMap_append] at step
    have tail := ih (fun q m => valid q (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.flatMap_cons,List.flatMap_append]
    exact (exchange ..).trans ((List.Perm.append step tail).trans (exchange ..))

private theorem split (xs : List Job) (extra : Job → List graph.Node) :
    (xs.flatMap (fun j => nodes j ++ extra j)).Perm (xs.flatMap nodes ++ xs.flatMap extra) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons j xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (exchange ..)

theorem supply (balance : Balance rs xs) (valid : ∀ r ∈ rs, Pays roots children extra r) :
    let heads := rs.map Record.head
    let es := heads.flatMap fun j => nodes j ++ extra j
    ((heads.flatMap bodies).flatMap roots ++ es.flatMap children).Subperm es := by
  unfold Balance at balance
  have full := balance.flatMap_right nodes
  rw [List.flatMap_append] at full
  have sub := (List.suffix_append (xs.flatMap nodes)
    ((rs.flatMap Record.below).flatMap nodes)).sublist.subperm.trans full.symm.subperm
  have more := sub.append (List.Subperm.refl ((rs.map Record.head).flatMap extra))
  exact (paid valid).subperm.trans (more.trans (split _ extra).symm.subperm)

end RustM4.Clauses.CopyWalk.Pool
