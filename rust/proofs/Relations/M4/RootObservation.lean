import Relations.M4.Rows

/-! The canonical entry tests the wired root. When a row needs input
the callback represents precisely the earlier rows, including their
state changes, failure or incomplete outcome. -/

namespace RustM4.Rows

open katlang_kernel KatLang

def Observation (e : exposure.Exposure) (spell : graph.Name → Ident)
    (root : Algorithm) (gate : exposure.rows.Gate) : Prop :=
  ∀ ctx : EvalCtx,
    let wired := wireToCaller ctx root
    match gate with
    | .Ready => wired.acceptsZeroSuppliedArguments = true ∧ e.rows = none
    | .Whole _ => wired.acceptsZeroSuppliedArguments = false ∧ e.rows = none ∧
        ∀ (α : Type) (run : Algorithm → EvalM CountedResult) (s : EvalState),
          (missingRootInputsWith (α := α) run wired []).runState s =
            (.error (.unresolvedImplicitParams root.params),s)
    | .Before i => wired.acceptsZeroSuppliedArguments = false ∧
        ∃ r ns, e.rows = some r ∧ r.first = i ∧ ns ≠ [] ∧
        rootRowGate? wired (written r spell) = some (root.output.take i.val,ns) ∧
        ∀ (α : Type) (run : Algorithm → EvalM CountedResult) (s : EvalState),
          (missingRootInputsWith (α := α) run wired (written r spell)).runState s =
            match root.output.take i.val with
            | [] => (.error (.unresolvedImplicitParams ns),s)
            | first::rest =>
              match (run (wired.withOutput (first::rest))).runState s with
              | (.ok _,s') => (.error (.unresolvedImplicitParams ns),s')
              | (.error failure,s') => (.error failure,s')
              | (.incomplete,s') => (.incomplete,s')

end RustM4.Rows
