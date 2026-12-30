import Proofs.M4.HostStorage

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

def addresses {α : Type} (v : Vec α) : List Usize :=
  List.ofFn fun i : Fin v.val.length =>
    Usize.ofNatCore i.val (by
      have bound := i.isLt.trans_le v.property
      simp [Usize.max,Usize.numBits] at bound ⊢
      omega)

theorem covered {α : Type} (v : Vec α) (i : Usize) :
    i ∈ addresses v ↔ i.val < v.val.length := by
  simp only [addresses,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact j.isLt
  intro inside
  exact ⟨⟨i.val,inside⟩,UScalar.eq_of_val_eq rfl⟩

def vertices (g : graph.Graph) : List Part :=
  (addresses g.bodies).map preflight.Part.Body ++ (addresses g.levels).map preflight.Part.Level ++
  (addresses g.nodes).map preflight.Part.Expr ++
  (addresses g.rows).map (fun r => preflight.Part.Rows r true) ++
  (addresses g.rows).map (fun r => preflight.Part.Rows r false) ++
  (addresses g.patterns).map preflight.Part.Head ++ (addresses g.patterns).map preflight.Part.Patterns

theorem size (g : graph.Graph) : (vertices g).length = cells g := by
  simp [vertices,addresses,cells]
  omega

theorem within (g : graph.Graph) (p : Part) : p ∈ vertices g ↔ InRange g p := by
  cases p
  case Rows r b => cases b <;> simp [vertices,InRange,covered]
  all_goals simp [vertices,InRange,covered]

theorem profile_weight (q : Profile) (h : InRange g p) :
    ∃ n, ∀ site, ∃ s, Charge g q site p n s := by
  cases p with
  | Body => exact ⟨1,fun _ => ⟨_,.body⟩⟩
  | Level => exact ⟨1,fun _ => ⟨_,.level⟩⟩
  | Rows => exact ⟨0,fun _ => ⟨_,.rows⟩⟩
  | Expr i =>
    have inside : i.val < g.nodes.val.length := h
    exact ⟨_,fun _ => ⟨_,.expr (List.getElem?_eq_getElem inside)⟩⟩
  | Head i =>
    have inside : i.val < g.patterns.val.length := h
    exact ⟨_,fun _ => ⟨_,.head (List.getElem?_eq_getElem inside)⟩⟩
  | Patterns i =>
    have inside : i.val < g.patterns.val.length := h
    exact ⟨_,fun _ => ⟨_,.patterns (List.getElem?_eq_getElem inside)⟩⟩

theorem weight (h : InRange g p) :
    ∃ n, ∀ site, ∃ s, Charge g .Evaluation site p n s :=
  profile_weight .Evaluation h

end RustM4.Host.Storage
