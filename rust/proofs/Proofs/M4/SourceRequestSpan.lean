import Proofs.M4.ResolutionPlacement

/-! The number of body slots after source admission is the number
obtained by acquisition. The admission wrapper changes the nodes
and host levels. It cannot consume the next fresh body handle. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

theorem request_span {t cap profile ops policy inputs a v}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    ∃ l start, acquire t a.document profile ops policy inputs = .ok l ∧
      scope.build l.program l.prelude l.root = .ok start ∧
      a.program.bodies.val.length = l.program.bodies.val.length ∧
      a.scopes.levels.val.length =
        max start.levels.val.length l.program.bodies.val.length := by
  obtain ⟨l,start,acquired,built,line⟩ := Access.lineage call verdict
  obtain ⟨_,_,_,_,_,_,_,load,pass,ok,_,_,_,_,_,checked⟩ := Access.source_entry call verdict
  cases Result.ok_injective (acquired.symm.trans load)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,same,_,_,_,_,_,_,_,_,_,trace,
    _,_,_,_,_,ids,_⟩ := (Applied.join pass ok).route
  have stable := (Access.Placement.resolved trace).trans (Access.Placement.identity_frame ids)
  rw [same] at stable
  obtain ⟨_,shape,_⟩ := Access.admission_gate checked
  have size : a.program.bodies.val.length = l.program.bodies.val.length := by
    rw [shape]
    exact stable.fixed.length
  exact ⟨l,start,acquired,built,size,by rw [line.length,size]⟩

end RustM4.Clauses
