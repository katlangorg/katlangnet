import Proofs.M4.RowPatterns

/-! Rust decides arity at the top level. The missing-input arm of the
canonical runner tests the wired algorithm, with all nested patterns
and names still present. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel KatLang

variable {g : graph.Graph} {spell : graph.Name → Ident}
  {xs : List graph.Pattern} {qs : List ParameterPattern}

private theorem width (h : HostTree.Parameters g spell xs qs) :
    xs.length = qs.length := by
  induction h with
  | nil => rfl
  | capture _ _ _ _ tail | sequence _ _ _ _ _ tail | list _ _ _ _ _ tail
  | unpacking _ _ _ _ _ tail => exact congrArg Nat.succ tail

theorem supply (h : HostTree.Parameters g spell xs qs) :
    Cardinality.required xs = !(ParameterPattern.minimumSuppliedSlots qs == 0) := by
  have n := width h
  cases xs with
  | nil => cases h; rfl
  | cons p rest =>
    cases rest with
    | nil =>
      cases h with
      | @capture _ b _ _ kind _ _ more =>
        cases more
        cases mode : b.mode <;>
          simp only [Cardinality.required,List.map_cons,List.map_nil,Cardinality.head,kind,
            HostTree.mode,mode] <;> rfl
      | sequence kind _ _ more | list kind _ _ more | unpacking kind _ _ more =>
        cases more
        simp only [Cardinality.required,List.map_cons,List.map_nil,Cardinality.head,kind]
        rfl
    | cons q tail =>
      have nonzero : ParameterPattern.minimumSuppliedSlots qs ≠ 0 := by
        simp only [List.length_cons] at n
        unfold ParameterPattern.minimumSuppliedSlots
        split <;> omega
      rw [show (ParameterPattern.minimumSuppliedSlots qs == 0) = false from
        beq_eq_false_iff_ne.mpr nonzero]
      unfold Cardinality.required
      split
      · rename_i valid
        unfold RustBinder.Valid at valid
        have no : ¬ 0 ≥ needMinimumSuppliedSlots ((p::q::tail).map Cardinality.head) := by
          unfold needMinimumSuppliedSlots
          rw [List.length_map,List.length_cons,List.length_cons]
          omega
        rw [needAcceptsCardinality,decide_eq_false no]
        rfl
      rfl

theorem Decodes.demand {e : exposure.Exposure} {id : graph.Instance}
    {wired : Algorithm} {a : graph.Algorithm} {v : alloc.vec.Vec graph.Pattern}
    (source : Decodes e g id spell wired) (stored : g.bodies.val[id.val]? = some a)
    (inferred : a.kind = .Inferred) (read : g.patterns.val[a.parameters.val]? = some v)
    (ctx : EvalCtx) :
    (wireToCaller ctx wired).acceptsZeroSuppliedArguments = !Cardinality.required v.val ∧
    (wireToCaller ctx wired).params = wired.params ∧
    (wireToCaller ctx wired).output = wired.output := by
  cases source with
  | ordinary whole _ params names _ _ _ _ =>
    cases Option.some.inj (whole.stored.symm.trans stored)
    cases Option.some.inj (params.symm.trans read)
    rw [supply names,Bool.not_not]
    unfold wireToCaller
    split <;> exact ⟨rfl,rfl,rfl⟩
  | family whole kind | «alias» whole kind | native whole kind =>
    cases Option.some.inj (whole.stored.symm.trans stored)
    rw [inferred] at kind
    cases kind

end RustM4.Rows
