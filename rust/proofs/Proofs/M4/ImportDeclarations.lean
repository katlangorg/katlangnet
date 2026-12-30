import Proofs.M4.ImportTables
import Proofs.M4.FamilyBudget
import Proofs.M4.MeterStorage

/-! Rebasing preserves the exact list of edits, up to adding the body
offset. Each parameter list is a valid raw address even if the group
will later be refused. No successful parse diagnostic is needed. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel Lowering ParserRoom

variable {u : graph.Unit} {g a : graph.Graph} {t : RustM3.Units}
  {d : raw.Document} {cap : Usize} {profile : reader.Profile}

private theorem member {p : raw.Declaration}
    (slots : PatternSlots.Valid d.tree)
    (room : g.patterns.val.length + d.tree.patterns.val.length ≤ Usize.max)
    (old : ValidMember (baseOf 0#usize a) t d.tree
      (a.bodies.val.length + d.tree.bodies.val.length) p) :
    ValidMember (baseOf u g) t d.tree (g.bodies.val.length + d.tree.bodies.val.length) p := by
  cases old with
  | single spelling before =>
    apply ValidMember.single spelling
    simpa [baseOf] using before
  | assignment hit flat before =>
    apply ValidMember.assignment hit flat
    simpa [baseOf] using before
  | family hit nonempty spelling plain valid =>
    apply ValidMember.family hit nonempty spelling plain
    intro c use
    have low := slots.groups _ (List.mem_of_getElem? hit) c use
    refine ⟨?_,?_⟩
    · simpa [baseOf] using (valid c use).1
    simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    omega

theorem budget (read : parser.parse t cap profile = .ok d)
    (room : Space g (allocationCount d))
    (chain : g.links.val.length + d.tree.links.val.length ≤ Usize.max) :
    Budget u g t d := by
  obtain ⟨_,_,again,_,old,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨fit,slots⟩ := tables (u := u) read old.tables room chain
  exact ⟨fit,slots,fun s mem p use =>
    member (PatternSlots.parsed read) fit.patterns (old.members s mem p use),
    Registry.distinct.mpr (Registry.distinct.mp old.separate),room⟩

end RustM4.SourceImage.Imported
