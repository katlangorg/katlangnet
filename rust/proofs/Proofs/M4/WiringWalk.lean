import Proofs.M4.WiringConnected

/-! No module table. The first structural walk needs the stored
addresses of every child, including the lists introduced by
deconstruction. It follows no edge from a name to its spelling. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel Host.Storage Structural SourceImage

variable {l : Loaded} {ops : Slice prelude.Operation}

theorem Wiring.route (stage : Available l) (links : Wiring.Sound l.program)
    (lists : Wiring.Nested l.program) :
    Host.Storage.Traversable l.program l.program.bodies.val.length := by
  refine ⟨stage.patterns,stage.readable.properties,?_,stage.room,le_rfl,?_,links.members,?_,
    stage.data.items,stage.data.links,?_⟩
  · simp [stage.levels]
  · intro a hit
    have body := links.bodies a hit
    refine ⟨stage.readable.opens a hit,stage.readable.outputs a hit,body.signature,
      by simp [body.parent],?_,body.arms⟩
    cases kind : a.kind
    case Alias => exact (body.head _ _ _ kind).elim
    all_goals exact trivial
  · intro e mem
    rcases stage.data.terms e mem with source|fresh
    · exact .inl source
    generalize e.term = term at fresh ⊢
    cases fresh with
    | read => exact .inr ⟨_,rfl⟩
    | block valid => exact .inl (.ordinary valid)
    | call funId row => exact .inl (.ordinary ⟨funId,row⟩)
  intro ps seen p mem
  have edge := lists ps seen p mem
  have := stage.patterns
  cases shape : p.kind <;>
    simp [Wiring.EdgeAt,shape,subgroup,bare,InRange] at edge ⊢ <;> assumption

theorem source_walk {t cap profile policy doc}
    (read : parser.parse t cap profile = .ok doc) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t doc profile ops policy none = .ok l) :
    Walk l := by
  have stage := available read fit run
  exact stage.walk (Wiring.route stage (Wiring.connected read fit run) (Wiring.lists read fit run))

theorem submission_walk (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d l r, parser.parse t cap profile = .ok d ∧
      katlang_kernel.acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ reports.Reports.new d.diagnostics = .ok r ∧
      notified r false (l.modules.missing,l.initial) ∧ Walk l := by
  obtain ⟨d,read,l,r,run,ok,start,events⟩ := ParserRoom.Extent.parse_acquire t cap profile fit policy
  exact ⟨d,l,r,read,run,ok,start,events,source_walk read fit run⟩

end RustM4.Configured.Absent
