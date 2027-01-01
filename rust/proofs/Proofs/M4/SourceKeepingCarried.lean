import Proofs.M4.SourceKeepingBodies
import Proofs.M4.SourceKeepingStages
import Proofs.M4.SourceRecordingCarried

/-! Detection and planned rewrite together. What they put into the bodies leads to loaded
expressions, and the parameter lists of the bodies stay short. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural SourceAdmission.SourceBranches
open Access.Root
open SourceRecording (Shut Sound Longer Sited Fine Row Good Carried loaded_empty detected_pass)
open SourceReplaying (Assured source_choice_elects source_choice_lists)

variable {S : graph.Node → Prop} {N : Nat} {g h : graph.Graph} {r : graph.Rows} {l : Loaded}
  {a b : Analysis}

private theorem fine_onto {S' : graph.Node → Prop} {N' : Nat} {t : graph.Term}
    (fine : Fine S N Shut g t) (onto : ∀ n, Good S N Shut g n → Good S' N' Shut h n)
    (same : ∀ es, Ownership.children g t = some es → Ownership.children h t = some es) :
    Fine S' N' Shut h t := by
  obtain ⟨_,es,parts,below⟩ := fine
  exact ⟨fun _ _ => not_false,es,same es parts,fun x hit => onto _ (below x hit)⟩

private theorem row_onto {S' : graph.Node → Prop} {N' : Nat} (row : Row S N Shut g r)
    (onto : ∀ n, Good S N Shut g n → Good S' N' Shut g n) : Row S' N' Shut g r := by
  obtain ⟨_,v,read,good⟩ := row
  exact ⟨not_false,v,read,fun x hit => onto x (good x hit)⟩

private theorem sound_onto {S' : graph.Node → Prop} {N' : Nat} {x : graph.Algorithm}
    (sound : Sound S N g x) (onto : ∀ n, Good S N Shut g n → Good S' N' Shut g n) :
    Sound S' N' g x :=
  ⟨row_onto sound.opens onto,row_onto sound.output onto,
    fun n p q eq => onto n (sound.target n p q eq)⟩

/-- Both passes of a planned resolution within its limits. -/
theorem Reached.carried {k m g t h c n e o} (R : Reached l a b k m g t h c n e o) (q : Assured)
    (closed : ∀ n, S n → n.val < a.program.nodes.val.length ∧ ∃ e,
      a.program.nodes.val[n.val]? = some e ∧ Fine S a.program.nodes.val.length Shut a.program e.term)
    (low : ∀ l ∈ b.scopes.levels.val, ∀ n ∈ l.occurrences.val, n.val < a.program.nodes.val.length) :
    Carried S a.program.nodes.val.length a.program b.program := by
  obtain ⟨settled,x,extend,detect,_⟩ := R.chosen.toMapped
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have blank := SourceScheduledRewriting.blank_map input start
  obtain ⟨same,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨⟨v0,at0,empty0⟩,_⟩ := loaded_empty input
  rw [← same] at at0
  have zero : Row S a.program.nodes.val.length Shut a.program 0#usize :=
    ⟨not_false,v0,at0,by rw [empty0]; nofun⟩
  have P0 : Sited S a.program.nodes.val.length Shut a.program a.map := by
    refine ⟨le_rfl,nofun,closed,fun i p read => ?_⟩
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    rw [← Result.ok_injective blank] at read
    simp at read
  have first := detected_pass (P0.extend extend) zero low (detect R.fine)
  have program := R.more.program
  have G1 : Longer g h := by
    rw [program]
    exact ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩
  have bodies : h.bodies = g.bodies := by rw [program]
  have P2 := first.placed.grow G1.any
  let S' : graph.Node → Prop := fun n =>
    n.val < h.nodes.val.length ∧ Good S a.program.nodes.val.length Shut h n
  have more : a.program.nodes.val.length ≤ h.nodes.val.length := P2.size
  have lift (n) (good : Good S a.program.nodes.val.length Shut h n) :
      Good S' h.nodes.val.length Shut h n := by
    obtain ⟨_,read,_⟩ := P2.parts good
    exact .old ⟨(List.getElem?_eq_some_iff.mp read).choose,good⟩
  have P3 : Sited S' h.nodes.val.length Shut h t := by
    refine ⟨le_rfl,nofun,fun n mem => ?_,fun n p read => ⟨fun mem => lift _ ?_,fun late =>
      (P2.outs n p read).2 (by omega)⟩⟩
    · obtain ⟨e,read,fine⟩ := P2.parts mem.2
      exact ⟨mem.1,e,read,fine_onto fine lift fun _ parts => parts⟩
    · cases good : mem.2 with
      | old mem => exact (P2.outs n p read).1 mem
      | new late => rw [(P2.outs n p read).2 late]; exact mem.2
  have second := applied_pass (Q := fun ps => c.finished = true ∧ ∃ x ∈ c.plans.val, x.parameters = ps)
    P3 (row_onto (zero.grow (first.longer.trans G1).any) lift)
    (fun done => ((source_choice_elects q).elected _ _ _ _ _ _ _ _ _ _ _ R.chosen done).nodes)
    (fun done x hit => ⟨done,x,hit,rfl⟩) R.rewrote
  have drop (n) (good : Good S' h.nodes.val.length Shut b.program n) :
      Good S a.program.nodes.val.length Shut b.program n := by
    induction good with
    | old mem => exact mem.2.grow second.longer.any
    | new late read plain shut parts _ ih => exact .new (by omega) read plain shut parts ih
  have middle {i : Nat} {z} (last : b.program.bodies.val[i]? = some z) :
      ∃ y, g.bodies.val[i]? = some y := by
    have size := R.done.stable.fixed.length
    rw [bodies] at size
    have low := (List.getElem?_eq_some_iff.mp last).choose
    exact ⟨_,List.getElem?_eq_getElem (by omega)⟩
  refine ⟨(first.longer.trans G1).trans second.longer,?_,?_,?_,?_⟩
  · intro i x z one two row
    obtain ⟨y,mid⟩ := middle two
    exact row_onto (second.opens i y z (bodies ▸ mid) two
      (row_onto ((first.opens i x y one mid row).grow G1.any) lift)) drop
  · intro i x z one two fine
    obtain ⟨y,mid⟩ := middle two
    exact sound_onto (second.sound i y z (bodies ▸ mid) two
      (sound_onto ((first.sound i x y one mid fine).grow G1) lift)) drop
  · intro i x z one two
    obtain ⟨y,mid⟩ := middle two
    rcases second.kinds i y z (bodies ▸ mid) two with eq | alias_
    · rw [eq]
      exact first.kinds i x y one mid
    · exact .inr alias_
  · intro z hit
    obtain ⟨i,two⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨y,mid⟩ := middle two
    obtain ⟨v,ys,read,flat,few⟩ := source_choice_lists q R.chosen R.fine z.parameters (by
      rcases second.lists i y z (bodies ▸ mid) two with eq | planned
      · exact .inl ⟨y,List.mem_of_getElem? mid,eq.symm⟩
      · exact .inr planned)
    rw [← R.done.patterns] at read
    exact ⟨v,ys,read,SourceScheduledRewriting.expansion_same R.done.patterns flat,few⟩

end RustM4.Configured.SourceKeeping
