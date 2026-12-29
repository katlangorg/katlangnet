import Proofs.M4.MeterSource
import Proofs.M4.AccessSource

/-! Discharge the source storage and acquisition premises at
the callers of the ownership and placement lemmas when no module
table is supplied. The remaining graph premises stay explicit. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Ownership
open ParserRoom.Meter (parser_storage)

theorem standalone_queries {t cap profile ops policy a}
    (fit : CallerTables.Fits ops none)
    (run : with_modules t cap profile ops policy none = .ok a) (done : a.rewrites.complete = true) :
    ∃ l, parser.parse t cap profile = .ok a.document ∧
      katlang_kernel.acquire t a.document profile ops policy none = .ok l ∧
      Acquired t a.document profile ops none l ∧ a.facts.settled = true ∧
      ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
        (AllowsTraversal l → Directory l.program s ∧
          Completion.ScopeOrigins l.program l.prelude l.root s ∧ Queries l.program s) := by
  have room : ¬Loading.Over t none := by simp [Loading.Over]
  obtain ⟨d,l,parse,load,settled,s,build,answers⟩ :=
    owner_answers parser_storage fit room run done
  have read := (Route.entry run room).1
  cases Result.ok_injective (read.symm.trans parse)
  have image := no_table_image read fit load
  exact ⟨l,read,load,image,settled,s,build,answers image⟩

end RustM4.SourceImage

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel SourceImage RustM3.Projection
open ParserRoom.Meter (parser_storage)

theorem standalone_records {text cap profile ops policy a id}
    (fit : CallerTables.Fits ops none)
    (call : with_modules text cap profile ops policy none = .ok a)
    (root : a.root = some id) (ok : Eligible a) :
    ∃ l, katlang_kernel.acquire text a.document profile ops policy none = .ok l ∧
      Acquired text a.document profile ops none l ∧
      (Locations l → Layout a.program a.scopes ∧ Forest (physical a.program a.scopes) ∧
        ∃ b, a.program.bodies.val[id.val]? = some b ∧
          ∀ r, a.exposure.rows = some r → Rows.Current r id b ∧
            ∃ xs ns, a.program.rows.val[b.output.val]? = some xs ∧
              xs.val.length = r.names.val.length ∧
              Rows.First (r.names.val.map (·.val)) r.first.val ns) := by
  obtain ⟨l,load,answers⟩ := source_records parser_storage fit call root ok
  have room : ¬Loading.Over text none := by simp [Loading.Over]
  have image := no_table_image (Route.entry call room).1 fit load
  exact ⟨l,load,image,answers image⟩

end RustM4.Access.Placement
