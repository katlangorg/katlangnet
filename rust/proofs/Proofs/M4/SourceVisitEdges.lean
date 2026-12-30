import Proofs.M4.SourceProtection

/-! The physical validator enters pending children. The selected
network omits them. A visit can therefore refer to a selected part
or stop at an unavailable body, but it cannot descend through one. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Part Arc Children)
open HostRules.Regions

variable {g : graph.Graph} {i : graph.Node} {r : Network} {p q : Part}
    {keep : graph.Instance → Bool} {f c : Frame} {cs : List Frame}

def Examined (g : graph.Graph) (i : graph.Node) (r : Network) (p : Part) :=
  OpenAt (selected g r) (.Expr i) p ∨ available g p = false

theorem active_edge (active : Active g i (selected g r))
    (here : OpenAt (selected g r) (.Expr i) p) {xs : List Arc}
    (read : Children g true p xs) (hit : ∃ e ∈ xs, e.part = q) :
    available g q = true → q ∈ destinations (selected g r) p := by
  obtain ⟨es,old,eq⟩ := active.direct _ here.1
  cases children_same read old
  obtain ⟨e,mem,rfl⟩ := hit
  intro onPath
  exact List.mem_map.mpr ⟨e,by rw [eq]; exact List.mem_filter.mpr ⟨mem,onPath⟩,rfl⟩

theorem Examined.next (active : Active g i (selected g r))
    (here : OpenAt (selected g r) (.Expr i) p) {xs : List Arc}
    (read : Children g true p xs) (hit : ∃ e ∈ xs, e.part = q) :
    Examined g i r q := by
  cases onPath : available g q with
  | false => exact .inr onPath
  | true => exact .inl (active_child active here (active_edge active here read hit onPath))

theorem Examined.live (here : Examined g i r p) (ok : available g p = true) :
    OpenAt (selected g r) (.Expr i) p :=
  here.resolve_right (fun no => Bool.noConfusion (no.symm.trans ok))

theorem Examined.below (empty : g.levels.val = []) (bounds : Remaining g)
    (here : Examined g i r f.part) (down : HostRules.Below g keep f cs) (mem : c ∈ cs) :
    OpenAt (selected g r) (.Expr i) f.part ∧
      ∃ xs, Children g true f.part xs ∧ ∃ e ∈ xs, e.part = c.part := by
  have found {p : Path} {names : List graph.Name} {n : Option graph.Name} {arcs : List Arc}
      (hit : c ∈ HostRules.below p names n arcs) : ∃ e ∈ arcs, e.part = c.part := by
    obtain ⟨_,e,get,rfl⟩ := mem_below.mp hit
    exact ⟨e,List.mem_of_getElem? get,rfl⟩
  cases down with
  | @body j _ _ a _ _ read live kids _ =>
    have get : g.bodies.val[j.val]? = some a := read
    exact ⟨here.live (by simp [available,get,live]),_,kids,found mem⟩
  | @waiting j _ _ a read _ =>
    have none : a.parent = none := by
      cases eq : a.parent with
      | none => rfl
      | some k =>
        have small := (bounds.bodies _ (List.mem_of_getElem? read)).2.2.2.1 k (by simp [eq])
        simp [empty] at small
    simp [none] at mem
  | level get _ _ _ _ => simp [empty] at get
  | expr kids | rows kids => exact ⟨here.live rfl,_,kids,found mem⟩
  | head | patterns => contradiction

theorem Examined.child (active : Active g i (selected g r)) (empty : g.levels.val = [])
    (bounds : Remaining g) (here : Examined g i r f.part)
    (down : HostRules.Below g keep f cs) (mem : c ∈ cs) :
    Examined g i r c.part := by
  obtain ⟨live,_,read,hit⟩ := here.below empty bounds down mem
  exact next active live read hit

end RustM4.SourceAdmission
