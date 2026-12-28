import Relations.M4.Equations
import Proofs.M4.Iteration

namespace RustM4.Equations

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

theorem formed {s : signature.System} (closed : safe s) (decode : Decode)
    (forwardable : graph.Instance → List KatLang.Ident) :
    (project s decode forwardable).WellFormed := by
  constructor
  · simpa [project,System.ofList] using List.nodup_range (n := s.equations.val.length)
  intro k key r member
  have bound : k < s.equations.val.length := by simpa [project,System.ofList] using key
  let e := s.equations.val[k]
  have entry : (project s decode forwardable).equation k = equation decode (forwardable e.owner) e := by
    simp [project,System.ofList,List.getD, List.getElem?_eq_getElem bound,e]
  rw [entry] at member
  change r ∈ e.reads.val.map _ at member
  obtain ⟨x,occurs,rfl⟩ := List.mem_map.mp member
  have domain := closed e (List.getElem_mem _) x occurs
  constructor
  · intro j read
    cases t : x.target with
    | External => simp [decodeRead,t] at read
    | Equation i =>
      have eq : i.val = j := by simpa [decodeRead,t] using read
      subst j
      simpa [project,System.ofList] using domain.1 i t
  intro j guard
  obtain ⟨i,get,eq⟩ := Option.map_eq_some_iff.mp guard
  subst j
  simpa [project,System.ofList] using domain.2 i get

theorem active (decode : Decode) (opened : Nat → Bool) (x : Read) :
    (decodeRead decode x).active opened = (x.guard.map (fun k => opened k.val)).getD true := by
  cases h : x.guard <;> simp [Reference.active,decodeRead,h]

theorem bindings (decode : Decode) (x y : Read) :
    (decodeRead decode x).identity = (decodeRead decode y).identity ↔ x.identity = y.identity :=
  ⟨UScalar.eq_of_val_eq,fun h => congrArg (·.val) h⟩

end RustM4.Equations
