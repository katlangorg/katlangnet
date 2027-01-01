import Proofs.M4.SourceRecordingDepth
import Proofs.M4.SourceRecordingImports

/-! The parameter lists of a resolved program in one table. Each body pays
for its own list. The captures of the scopes come from the loaded lists. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceAdmission.SourceBranches
open SourceSettling (Weighed)
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections)

variable {l : Loaded} {a b : Analysis}

/-- Every entered body adds the names of one list. -/
private theorem captured {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes} {xs ys} {K : Nat}
    (lists : ∀ ps zs, Ownership.NamesAt g ps zs → zs.length ≤ K)
    (path : Ownership.Prefix g p s xs t ys)
    (start : s.captures.entries.val.length ≤ s.order.val.length * K) :
    t.captures.entries.val.length ≤ t.order.val.length * K := by
  induction path with
  | refl => exact start
  | next _ step ih =>
    cases step with
    | shared | present | last | child => exact ih
    | occurrence _ _ _ _ record =>
      rw [record.binders,record.order]
      exact ih
    | openLevel _ _ registered =>
      obtain ⟨ps,named,more⟩ := registered.captures
      have := lists _ _ named
      rw [registered.order,List.length_append,List.length_singleton,Nat.succ_mul]
      omega

/-- The captures of a settlement. -/
private theorem captures_few {s f k m} (state : Schedule.Settled l a s f k m) :
    s.captures.entries.val.length ≤ a.program.bodies.val.length * 134217728 := by
  have lists := (SourceSettling.settled_lists state).1
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ :=
    Schedule.initial_lookup Expansion.ParserJobs.source_parser_actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨_,_,_,_,_,seed,_,_,_,path,_,captures,_,_,_,order,_,_⟩ := first.owners
  have kept := Ownership.Settlement.tracks run
  rw [kept.captures,captures]
  rw [same] at lists ⊢
  cases root : l.root with
  | none =>
    rw [root] at path
    change _ = _ at path
    rw [path,seed.noInput]
    exact Nat.zero_le _
  | some i =>
    rw [root] at path
    obtain ⟨_,_,path⟩ := path
    have few := (path.census seed.census).entered
    have total := captured (K := 134217728) (fun ps zs named => by
      obtain ⟨v,read,flat⟩ := named
      obtain ⟨ys,other,small⟩ := lists v (List.mem_of_getElem? read)
      rwa [flat.unique other]) path (by rw [seed.noInput]; exact Nat.zero_le _)
    exact total.trans (Nat.mul_le_mul_right _ (by omega))

private theorem paid (P : Nat → Prop) [DecidablePred P] (K : Nat) (xs : List Nat) :
    (xs.map fun i => if P i then K else 0).sum = (xs.filter fun i => decide (P i)).length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : P x
    · simp [h,Nat.add_mul,Nat.add_comm]
    · simp [h]

/-- The parameter lists of a resolved program fit into one table. -/
theorem source_weighed_lists (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (short : Shortened) : Weighed := by
  classical
  intro l input a old start b call clean
  obtain ⟨k,m,g,t,h,c,n,e,o,R⟩ := reached wide narrow few elect input start call clean
  have uses := (recorded R.stages.toSettled).2
  have C := R.carried (S := fun _ => False) short elect nofun fun x hit n use =>
    (uses x hit n use).stored
  let P : Nat → Prop := fun i => ∃ x ∈ b.program.bodies.val, x.parameters.val = i
  refine ⟨fun i => if P i then 402653184 else 0,fun i _ x read => ?_,?_⟩
  · obtain ⟨v,ys,at_,flat,small⟩ := C.lists x (List.mem_of_getElem? read)
    refine ⟨v,ys,at_,flat,?_⟩
    have here : P x.parameters.val := ⟨x,List.mem_of_getElem? read,rfl⟩
    dsimp only
    rwa [ite_eq_left here]
  have bodies := R.bodies
  have same := R.stable.fixed.length
  have captures := captures_few R.stages.toSettled
  have lists : ((List.range b.program.patterns.val.length).filter fun i => decide (P i)).length ≤
      b.program.bodies.val.length := by
    have := ((List.nodup_range (n := b.program.patterns.val.length)).filter
      (fun i => decide (P i))).subperm
      (l₂ := b.program.bodies.val.map fun x => x.parameters.val) (fun i hit => by
        obtain ⟨x,mem,eq⟩ := of_decide_eq_true (List.mem_filter.mp hit).2
        exact List.mem_map.mpr ⟨x,mem,eq⟩)
    simpa using this.length_le
  rw [paid]
  have one := Nat.mul_le_mul_right 402653184 (lists.trans bodies)
  have two := Nat.mul_le_mul_right 134217728 (same ▸ bodies)
  have big := SourceScheduledRewriting.wide_max wide
  omega

end RustM4.Configured.SourceRecording
