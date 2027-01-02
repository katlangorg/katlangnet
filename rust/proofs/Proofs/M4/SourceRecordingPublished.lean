import Proofs.M4.SourceRecordingAddresses
import Proofs.M4.SourceRecordingPasses
import Proofs.M4.SourceRecordingSingle

/-! The storage premise of the publication. The admitted program is the
resolved one with other identities and one more expression, the block of the
root. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural Ownership Schedule
open RustM3.Projection SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Under Elections)
open SourceScheduledChecks (Standings Stamped)
open katlang_kernel.«structure» (Facts)

variable {g h p : graph.Graph} {l : Loaded} {a b : Analysis} {s : scope.Scopes} {f : Facts}
  {ns : alloc.vec.Vec graph.Expression}

private theorem Grounded.map (over : ∀ {x es}, Children g false x es → Children h false x es)
    {x : Part} (G : Grounded g x) : Grounded h x := by
  induction G with
  | intro read _ ih => exact .intro (over read) ih

/-- A new last expression leaves the children of every stored part. -/
private theorem wrapped (nodes : g.nodes.val <+: ns.val) {last x es} (read : Children g last x es) :
    Children {g with nodes := ns} last x es := by
  cases read with
  | body read rel small => exact .body read rel small
  | level at_ read rel small => exact .level at_ read rel small
  | expr read parts => exact .expr (prefix_read nodes read) parts
  | rows read => exact .rows read
  | patterns read => exact .patterns read
  | head => exact .head

/-- A complete rewrite follows a finished selection without a refusal. -/
private theorem asked {k m t c n r p u z} {h : graph.Graph}
    (state : Schedule.Rewrote l a s f k m g t h c n r p u z) (done : r.complete = true) :
    c.finished = true ∧ signature.Selection.refused c 0#usize = .ok false := by
  have run := state.rewrote
  unfold rewrite.apply at run
  obtain ⟨e,new,run⟩ := returned run
  have empty : e.complete = false := by
    unfold rewrite.Rewrites.empty at new
    obtain ⟨_,_,new⟩ := returned new
    obtain ⟨_,_,new⟩ := returned new
    obtain ⟨_,_,new⟩ := returned new
    obtain ⟨_,_,new⟩ := returned new
    cases Result.ok_injective new
    rfl
  split at run
  · rename_i finished
    obtain ⟨d,ask,run⟩ := returned run
    cases d with
    | false => exact ⟨finished,ask⟩
    | true =>
      cases Result.ok_injective run
      rw [empty] at done
      cases done
  · cases Result.ok_injective run
    rw [empty] at done
    cases done

/-- The identified program differs from the resolved one in identities only. -/
private theorem identified {d out access}
    (call : materialization.Deferred.identify d g s access = .ok (out,h)) : Same g h := by
  have stamp := Access.Placement.identity_stamp call
  have slots := Schedule.identity_storage call
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,rows,patterns,links⟩ := slots
  obtain ⟨members,names,levels,fields⟩ := stamp
  refine ⟨h.bodies,h.next_identity,?_,fields⟩
  cases g
  cases h
  simp_all

/-- The admitted program has one more expression, the block of the root. -/
private theorem admitted {v} {i : graph.Instance} (run : admission.check_root g i = .ok (v,h))
    (empty : g.levels.val = []) :
    ∃ ns, h = {g with nodes := ns} ∧ ns.val = g.nodes.val ++ [⟨.Block i,none,none⟩] := by
  obtain ⟨count,nodes,same,_⟩ := Access.admission_frame run
  have levels : h.levels = g.levels := by
    apply alloc.vec.Vec.ext
    rw [empty] at count ⊢
    exact List.length_eq_zero_iff.mp count
  exact ⟨h.nodes,by rw [levels] at same; exact same,nodes⟩

/-- Every address of the admitted program is stored. -/
private theorem admitted_stored (size : SourceScheduledChecks.Sized l g) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length)
    (nodes : ns.val = g.nodes.val ++ [⟨.Block i,none,none⟩]) :
    Host.Storage.Addressed {g with nodes := ns} g.bodies.val.length := by
  obtain ⟨R,_,_⟩ := size.arena.wrap size.listed size.once size.arms size.count inside nodes
  have old := size.addressed
  exact ⟨old.groups,old.properties,old.levels,R.room,old.bodies,R.bodies,old.members,R.terms,
    R.rows,R.chains,R.patterns⟩

/-- The addresses that the publication of an eligible program reads are stored. -/
theorem source_scheduled_addresses (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (short : Shortened) (facts : Standings)
    (declined : Declined) : Schedule.Addresses := by
  intro l input a pass yes id root h checked _
  obtain ⟨x,b,d,P⟩ := passed Expansion.ParserJobs.source_parser_actions input pass yes
  have clear := P.trace.clear
  obtain ⟨old,start⟩ := P.start
  have state : Stamped l x b d a.program :=
    ⟨⟨input,P.start,P.run,clear,facts l input x old start b P.run clear⟩,P.stamped⟩
  have F := state.facts
  have size := state.sized
  obtain ⟨k,m,g,t,h',c,n,e,o,R⟩ := reached wide narrow few elect input start P.run clear
  have done : b.rewrites.complete = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := P.trace.stages
    rw [eq]
  obtain ⟨finished,ask⟩ := asked R.stages done
  have chosen := R.stages.toChosen
  have E := elect.elected _ _ _ _ _ _ _ _ _ _ _ chosen finished ask
  have listed := elect.ordered _ _ _ _ _ _ _ _ _ _ _ chosen finished ask
  have inside : id.val < a.program.bodies.val.length := by
    obtain ⟨i,enter,low⟩ := size.root
    rw [(Applied.join pass yes).root,enter] at root
    cases root
    exact low
  obtain ⟨ns,rfl,nodes⟩ := admitted checked size.listed.1
  have addressed := admitted_stored size inside nodes
  have grown : a.program.nodes.val <+: ns.val := nodes ▸ List.prefix_append ..
  have same := identified P.stamped
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have stable := F.stable.trans (Access.Placement.identity_stamp P.stamped).stable
  have full : b.program.nodes.val <+: ns.val := slots.1 ▸ grown
  have V : Shown x.program {a.program with nodes := ns} b.scopes b.facts := by
    refine ⟨F.ground,F.held,⟨⟨stable.members,stable.names,stable.levels,stable.fields⟩,
      F.nodes.trans full,slots.2.1 ▸ F.rows,slots.2.2.2 ▸ F.links,slots.2.2.1 ▸ F.patterns⟩,
      fun y hit => ?_,fun y hit n row => ?_,?_⟩
    · exact (addressed.entries y hit).2.1
    · exact ((source_carried wide narrow few elect short state.toStood
        (settled_grounded narrow few R.stages.toSettled R.fine R.firm.rows y hit n row)).map
          same.children).map (wrapped grown)
    · obtain ⟨d,_,form,_,all,_⟩ := addressed.profile .Source
      exact ⟨_,d,form,all⟩
  rw [P.selection,R.selection,P.facts,P.map]
  refine ⟨fun j _ _ => declined _ _ _ _ _ _ _ _ _ _ _ chosen finished j,
    V.recoveries F.recovered.1 F.recovered.2,V.endpoints,V.markers,fun i hit => ?_⟩
  have low := V.ground.listed i (listed i hit)
  have level := List.getElem?_eq_getElem (V.ground.levels.symm ▸ low)
  refine ⟨_,prefix_read (by rw [completed_levels P.covered]; exact List.prefix_append ..) level,
    fun _ _ => ?_⟩
  have own := List.getElem?_eq_getElem (V.held.summaries.symm ▸ low)
  have mem := List.mem_of_getElem? own
  refine ⟨_,own,fun _ _ _ n row => V.runtime ((V.held.summed _ mem).row n row)
    (V.finite _ mem n row),fun xs here n use => ?_⟩
  have used := E.nodes xs (List.mem_of_getElem? here) n use
  exact ⟨by rw [E.uses]; exact used,
    V.consults full F.places F.origins F.arena.terms (used.trans_le R.done.nodes.length_le)⟩

end RustM4.Configured.SourceRecording
