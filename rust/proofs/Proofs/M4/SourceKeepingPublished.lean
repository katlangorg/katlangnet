import Proofs.M4.SourceKeepingDepth
import Proofs.M4.SourceKeepingStanding
import Proofs.M4.SourceRecordingAddresses
import Proofs.M4.SourceRecordingSingle
import Proofs.M4.GateAdmission

/-! The storage premise of the publication. The admitted program is the resolved one with other
identities and one more expression, the block of the root. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural Ownership Schedule
open SourceReplaying (Assured RowRoom source_choice_elects)
open SourceRecording (Same Grounded Shown prefix_read settled_grounded)
open katlang_kernel.«structure» (Facts)

variable {g h : graph.Graph} {l : Loaded} {a b : Analysis} {s : scope.Scopes}
  {d : materialization.Deferred} {i : graph.Instance} {ns : alloc.vec.Vec graph.Expression}

private theorem grounded_map {x : Part} (G : Grounded g x)
    (over : ∀ {x es}, Children g false x es → Children h false x es) : Grounded h x := by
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

/-- A complete rewrite follows a finished selection. -/
private theorem asked {t sc f c n r p u z}
    (run : katlang_kernel.rewrite.apply h t sc f c n = .ok (r,p,u,z)) (done : r.complete = true) :
    c.finished = true := by
  unfold katlang_kernel.rewrite.apply at run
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
  · assumption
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
private theorem admitted {v} (run : admission.check_root g i = .ok (v,h))
    (empty : g.levels.val = []) :
    ∃ ns, h = {g with nodes := ns} ∧ ns.val = g.nodes.val ++ [⟨.Block i,none,none⟩] := by
  obtain ⟨count,nodes,same,_⟩ := Access.admission_frame run
  have levels : h.levels = g.levels := by
    apply alloc.vec.Vec.ext
    rw [empty] at count ⊢
    exact List.length_eq_zero_iff.mp count
  exact ⟨h.nodes,by rw [levels] at same; exact same,nodes⟩

/-- Every address of the admitted program is stored. -/
private theorem admitted_stored (size : SourceScheduledChecks.Sized l g)
    (inside : i.val < g.bodies.val.length)
    (nodes : ns.val = g.nodes.val ++ [⟨.Block i,none,none⟩]) :
    Host.Storage.Addressed {g with nodes := ns} g.bodies.val.length := by
  obtain ⟨R,_,_⟩ := size.arena.wrap size.listed size.once size.arms size.count inside nodes
  have old := size.addressed
  exact ⟨old.groups,old.properties,old.levels,R.room,old.bodies,R.bodies,old.members,R.terms,
    R.rows,R.chains,R.patterns⟩

/-- What the later calls may read in the identified program. -/
private theorem stamped_sized (input : Schedule.Input l)
    (old : SourceScheduledChecks.Sized l b.program)
    (stamped : materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)) :
    SourceScheduledChecks.Sized l g := by
  have stamp := Access.Placement.identity_stamp stamped
  have stable := old.stable.trans stamp.stable
  obtain ⟨walk,arms,count⟩ := Schedule.census
    SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions input stable
  have length := stamp.stable.fixed.length
  have slots := Schedule.identity_storage stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨_,_,patterns,_⟩ := slots
  obtain ⟨i,root,low⟩ := old.root
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,load,_⟩ := input
  refine ⟨old.arena.identified stamped,stable,
    stable.listed (SourceImage.PropertyOwners.acquired load),
    Clauses.SourceFields.distinct load stable,arms,count,walk,?_,?_,i,root,length ▸ low⟩
  · rw [← patterns]
    exact old.groups
  · intro m hit
    rw [stamp.members] at hit
    rw [length]
    exact old.members m hit

/-- **The addresses that the publication of a resolved program reads are stored.** -/
theorem source_kept_addresses (q : Assured) (rows : RowRoom) (state : SourceKeeping.Stood l a b)
    (light : Light b) (done : Admitted b d g h s i) (base : Usize) :
    Schedule.Recoveries h b.facts ∧ Schedule.Endpoints b.facts ∧ Schedule.MarkerRows h b.facts ∧
      ∀ j ∈ b.selection.system.order.val, Schedule.Owner h s b.facts b.map b.selection base j := by
  have F := source_kept_standing q rows state light
  obtain ⟨_,_,_,_,_,_,_,_,_,R⟩ := reached q rows state
  obtain ⟨stamped,covered,complete,entry,checked⟩ := done
  have settled := R.chosen.toSettled
  have size := stamped_sized settled.input R.sized stamped
  have finished := asked R.rewrote complete
  have E := (source_choice_elects q).elected _ _ _ _ _ _ _ _ _ _ _ R.chosen finished
  have listed := (source_choice_elects q).ordered _ _ _ _ _ _ _ _ _ _ _ R.chosen finished
  have inside : i.val < g.bodies.val.length := by
    obtain ⟨j,enter,low⟩ := size.root
    obtain ⟨old,start⟩ := settled.start
    rw [R.root,(SourceSettling.begin_fields start).2.1,enter] at entry
    cases entry
    exact low
  obtain ⟨ns,rfl,nodes⟩ := admitted checked size.listed.1
  have addressed := admitted_stored size inside nodes
  have grown : g.nodes.val <+: ns.val := nodes ▸ List.prefix_append ..
  have same := identified stamped
  have slots := Schedule.identity_storage stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have stable := F.stable.trans (Access.Placement.identity_stamp stamped).stable
  have full : b.program.nodes.val <+: ns.val := slots.1 ▸ grown
  have V : Shown a.program {g with nodes := ns} b.scopes b.facts := by
    refine ⟨F.ground,F.held,⟨⟨stable.members,stable.names,stable.levels,stable.fields⟩,
      F.nodes.trans full,slots.2.1 ▸ F.rows,slots.2.2.2 ▸ F.links,slots.2.2.1 ▸ F.patterns⟩,
      fun y hit => ?_,fun y hit n row => ?_,?_⟩
    · exact (addressed.entries y hit).2.1
    · exact grounded_map (grounded_map (R.over q
        (settled_grounded q.narrow q.few settled R.fine R.firm.rows y hit n row)) same.children)
          (wrapped grown)
    · obtain ⟨d,_,form,_,all,_⟩ := addressed.profile .Source
      exact ⟨_,d,form,all⟩
  rw [R.selection]
  refine ⟨V.recoveries F.recovered.1 F.recovered.2,V.endpoints,V.markers,fun i hit => ?_⟩
  have low := V.ground.listed i (listed i hit)
  have level := List.getElem?_eq_getElem (V.ground.levels.symm ▸ low)
  refine ⟨_,prefix_read (by
    rw [completed_levels covered]; exact List.prefix_append ..) level,fun _ _ => ?_⟩
  have own := List.getElem?_eq_getElem (V.held.summaries.symm ▸ low)
  have mem := List.mem_of_getElem? own
  refine ⟨_,own,fun _ _ _ n row => V.runtime ((V.held.summed _ mem).row n row)
    (V.finite _ mem n row),fun xs here n use => ?_⟩
  have used := E.nodes xs (List.mem_of_getElem? here) n use
  exact ⟨by rw [E.uses]; exact used,
    V.consults full F.places F.origins F.arena.terms (used.trans_le R.done.nodes.length_le)⟩

end RustM4.Configured.SourceKeeping
