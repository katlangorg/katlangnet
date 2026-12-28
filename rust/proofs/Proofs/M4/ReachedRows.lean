import Proofs.M4.ReturnedSignature
import Proofs.M4.SourceCutoff
import Proofs.M4.SourceGate

/-! Composition without a predecoded root. The stored signature comes
from the actual input computation. Only the network interpretation
needs well-founded physical parents. The ready case needs no forest. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

private theorem required_patterns {g : graph.Graph} {id : graph.Instance}
    {f : exposure.Flow} {result} {a : graph.Algorithm} {v : alloc.vec.Vec graph.Pattern}
    (call : exposure.rows.Flow.row_inputs f g (some id) = .ok result)
    (stored : g.bodies.val[id.val]? = some a) (inferred : a.kind = .Inferred)
    (params : g.patterns.val[a.parameters.val]? = some v)
    (required : Cardinality.required v.val = true) :
    ∃ ps, Patterns.Expansion g v.val ps ∧ (Patterns.binders ps).length ≤ Usize.max := by
  simp only [exposure.rows.Flow.row_inputs,Rows.body stored,inferred,bind_ok,↓reduceIte,
    Cardinality.requires _ _ _ params,required] at call
  obtain ⟨⟨_,_⟩,read,_⟩ := returned call
  obtain ⟨_,ps,same,tree,_,fits⟩ := Rows.signature_read read
  cases Option.some.inj (same.symm.trans params)
  exact ⟨ps,tree,fits⟩

theorem reached_rows {t cap profile ops policy inputs a verdict}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (admissionAt : a.admission = some verdict) :
    Layout a.program a.scopes ∧
    ∃ id g b, a.root = some id ∧ a.document.root = some id ∧
      admission.check_root g id = .ok (verdict,a.program) ∧
      g.bodies.val[id.val]? = some b ∧
      (∀ r, a.exposure.rows = some r → b.kind = .Inferred) ∧
      (b.kind = .Inferred → ∃ v, g.patterns.val[b.parameters.val]? = some v ∧
        ((Cardinality.required v.val = false ∧ a.exposure.rows = none ∧
          exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready) ∨
         (Cardinality.required v.val = true ∧
          ∃ ps, Patterns.Expansion g v.val ps ∧
          (Forest (physical a.program a.scopes) →
            ∃ (d : Network) (needs : Nat → graph.Name → Bool),
              Routed d ∧ Root.Visits g a.scopes a.facts a.map id b d ∧
              (∀ j n, needs j n = true ↔ ∃ slot, d.rows[j]? = some slot ∧
                Reaches d slot ⟨n,id⟩) ∧
              match a.exposure.rows with
              | none => ∀ j, j < d.rows.length → Rows.inOrder (Patterns.binders ps) (needs j) = []
              | some r => Rows.Current r id b ∧
                Rows.Required (Patterns.binders ps) needs d.rows.length (r.names.val.map (·.val)) ∧
                ∃ ns, Rows.First (r.names.val.map (·.val)) r.first.val ns)))) := by
  obtain ⟨_,id,_,s,_,_,doc,_,_,ok,pub,root,entry,head,derive,checked⟩ :=
    source_entry run admissionAt
  have full : a.exposure.complete = true := by
    obtain ⟨_,_,_,_,same,_⟩ := Route.on_root pub ok root
    rw [same]
    exact ok.2.2.2.2.2.2
  obtain ⟨_,proof⟩ := derived derive full
  obtain ⟨_,_,_,created,_,_,_,rows,_⟩ := proof.actual
  obtain ⟨_,shape,_⟩ := admission_gate checked
  obtain ⟨b,stored,paramsAt⟩ := stored_head rows
  refine ⟨?_,id,s.program,b,entry,doc,checked,stored,?_,?_⟩
  · rw [shape]
    have layout := layout_created created
    exact ⟨layout.complete,layout.members⟩
  · intro r present
    rw [present] at rows
    obtain ⟨_,read,kind,_⟩ := Rows.saved_head rows
    cases Option.some.inj (read.symm.trans stored)
    exact kind
  intro inferred
  obtain ⟨v,params⟩ := paramsAt inferred
  refine ⟨v,params,?_⟩
  cases required : Cardinality.required v.val
  · exact .inl ⟨rfl,source_ready run admissionAt entry (body := b)
      (by rw [shape];exact stored) (by rw [shape];exact params) required⟩
  obtain ⟨ps,tree,space⟩ := required_patterns rows stored inferred params required
  refine .inr ⟨rfl,ps,tree,fun forest => ?_⟩
  have eq : physical a.program a.scopes = physical s.program a.scopes := by
    rw [shape]
    rfl
  rw [eq] at forest
  exact network_rows derive full stored inferred params required tree space head.toStarts forest

end RustM4.Access
