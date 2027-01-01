import Proofs.M4.SourceScheduledReadingsSignSettle
import Proofs.M4.SourceScheduledReadingsResolved
import Proofs.M4.SourceScheduledSettlement

/-! A resolved program records stored owners only: every parameter that the
facts name belongs to a body of the loaded program. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open SourceAdmission.SourceBranches Access Access.Root
open SourceScheduledSettlement (entry_ground)
open SourceScheduledChecks (Stood)

private theorem blank_index (B : Nat) : Signing B (scope.Index.new «structure».Resolution) := by
  unfold scope.Index.new
  exact .skip fun _ _ => .ok fun _ hit => absurd hit (by simp [alloc.vec.Vec.new])

/-- A settlement starts with facts that name nothing. -/
private theorem blank_facts (B : Nat) (p : prelude.Prelude) :
    Signing B («structure».Facts.empty p) := by
  have offers : Signing B «structure».opens.Offers.new := by
    unfold «structure».opens.Offers.new
    exact .skip fun _ _ => (blank_index B).step fun i ok => .ok ok
  unfold «structure».Facts.empty
  exact .skip fun _ _ => .skip fun _ _ => offers.step fun o ok =>
    .ok ⟨fun _ hit => absurd hit (by simp [alloc.vec.Vec.new]),ok⟩

/-- The loader saved the same facts in both layers. -/
private theorem first_layers {l : Loaded} {a : Analysis} {old}
    (input : Schedule.Input l) (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := input
  obtain ⟨_,_,_,_,opened,again,_⟩ :=
    SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image active
  cases Result.ok_injective (again.symm.trans start)
  have made := (Idle.settings load).2
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

/-- A resolution names stored owners only. -/
theorem rewritten_signed {l : Loaded} {a b : Analysis} (h : Stood l a b)
    (full : b.rewrites.complete = true) : ∀ r ∈ b.facts.references.val, ∀ o,
      r.resolution = .Parameter o → o.val < a.program.bodies.val.length := by
  obtain ⟨k,m,g,t,p,n,state⟩ := rewrote h full
  obtain ⟨old,start⟩ := state.start
  have input := state.input
  have run := state.run
  obtain ⟨ground,_⟩ := entry_ground Expansion.ParserJobs.source_parser_actions input start
    (SourceReachedSettlement.input_reads input)
  have facts : Good a.program.bodies.val.length a.facts :=
    (blank_facts _ _).run _ (SourceScheduledSettlement.opened start).2.1
  have scopes : Good a.program.bodies.val.length a.scopes := by
    refine ⟨Nat.le_of_eq ground.levels,fun y hit => ?_⟩
    obtain ⟨i,low,read⟩ := List.mem_iff_getElem.mp hit
    change (match y.parent with | some o => o.val < _ | none => True)
    split
    · rename_i o above
      have small : i < 2 ^ UScalarTy.Usize.numBits := by
        have most := a.scopes.levels.property
        have room : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          simp only [Usize.max,Usize.numBits]
          exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
        omega
      exact SourceScheduledChecks.parent_low (i := ⟨i,small⟩) ground
        (by rw [← ground.levels]; exact low) (List.getElem?_eq_some_iff.mpr ⟨low,read⟩) above
    · trivial
  have layers : Good a.program.bodies.val.length a.deferred.layers := by
    rw [first_layers input start]
    exact ⟨facts,facts⟩
  have all := (Sign.structure_settle a.program a.scopes a.facts a.deferred.layers a.meter
    scopes facts layers).run _ run
  intro r hit o same
  have fine : Good a.program.bodies.val.length r.resolution := all.2.1.1 r hit
  rw [same] at fine
  exact fine

end RustM4.Configured.SourceScheduledReadings
