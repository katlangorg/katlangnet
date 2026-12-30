import Proofs.M4.SourceDeclJobs
import Proofs.M4.SourceFamilyJobs

/-! A written group either points at its only translated body or
inserts a family between the declaring scope and the ordered arms.
Observe the same group step as the declaration loop. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering SourceDeclaredJobs RustM2

variable {g h : graph.Graph} {r : lower.Region} {i : raw.Group}
  {t : Slice U16} {tree : raw.Tree} {owner : graph.Instance} {cut left : Nat}
  {group : raw.Clauses} {head : raw.Clause} {cs : List raw.Clause} {ms : List graph.Member}

private theorem stored (step : Lowering.Entered r t tree owner (.Clauses i) g h ms left)
    (lookup : tree.groups.val[i.val]? = some group)
    (ready : Lowering.Available r t g owner group head) :
    lower.Region.family r owner group t g = .ok h := by
  let v : Vec raw.Declaration := .from [.Clauses i] (by have := RustM2.room; simp; omega)
  have tail : Rest (enumerated v).iter [raw.Declaration.Clauses i] := iterates v
  obtain ⟨j,get,done⟩ := RustM2.more tail
  have same := step.step _ j get
  obtain ⟨u,run,_⟩ := Lowering.family ready
  rw [lower.Region.members_loop,get,bind_ok] at same
  simp [fetch,lookup,run] at same
  have stop (z : graph.Graph) : lower.Region.members_loop j r owner t tree z = .ok z := by
    rw [lower.Region.members_loop,exhausted done,bind_ok]
    rfl
  rw [stop,stop] at same
  cases Result.ok_injective same
  exact run

theorem grouped (empty : Ownership.containsRows g 0#usize [])
    (low : owner.val < cut) (bound : cut ≤ g.bodies.val.length)
    (lookup : tree.groups.val[i.val]? = some group) (front : group.branches.val = head::cs)
    (word : Words.Within t head.name) (one : group.grouping = .Ordinary → cs = [])
    (valid : Addresses r cut group.branches.val)
    (unused' : Fresh g (targets r group.branches.val)) (start : Prepared g (1+left))
    (step : Lowering.Entered r t tree owner (.Clauses i) g h ms left) :
    Pass cut r g h (declared tree [.Clauses i]) ms := by
  have amount : extra group.grouping ≤ 1 := by cases group.grouping <;> simp [extra]
  have ready : Lowering.Available r t g owner group head := by
    refine ⟨word,⟨cs,front⟩,?_,fun c hit => ⟨(valid c hit).1.trans_le bound,(valid c hit).2⟩,
      low.trans_le bound,start.indexed,start.counted,by have := start.space.words; omega,
      by have := start.space.members; omega,by have := start.space.bodies; omega,
      by have := start.space.identities; omega⟩
    intro hint
    have sole : group.branches.val = [head] := by rw [front,one hint]
    refine ⟨sole,?_⟩
    intro a read
    obtain ⟨b,seen,_,blank⟩ := unused' (r.bodies.val + head.body.val) (by simp [targets,sole])
    cases Option.some.inj (read.symm.trans seen)
    exact blank
  have moved := later step.growth low (by
    simp only [writes,lookup]
    intro n hit
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hit
    exact (valid _ mem).1)
  obtain ⟨m,append,proof⟩ := source_family_jobs empty ready (stored step lookup ready)
  have read := List.getElem?_eq_getElem (low.trans_le bound)
  obtain ⟨a,seen,order⟩ := append _ _ read
  obtain ⟨b,get,prior⟩ := step.growth.order _ _ read
  have eq : b = a := Option.some.inj (get.symm.trans seen)
  subst b
  rw [ite_eq_left rfl] at order prior
  have same : ms = [m] := List.append_cancel_left (prior.symm.trans order)
  subst ms
  refine ⟨moved,?_⟩
  intro z next
  obtain ⟨ids,rs,pairs,actual,unique,inside,perm⟩ :=
    proof z next.grow.rows next.grow.members (next.family bound)
  refine ⟨rs,⟨actual,?_⟩,unique,inside⟩
  have align : List.Forall₂ (SourceFormJobs.placed r)
      ((group.branches.val.map (·.body)).map Job.body) (ids.map Job.body) :=
    List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr pairs)
  have orderByJob := List.Perm.map here perm
  rw [List.map_append,←addresses align] at orderByJob
  simpa only [declared,List.flatMap_cons,List.flatMap_nil,List.append_nil,destinations,lookup,
    Option.map_some,Option.getD_some,List.map_cons,List.map_nil,List.singleton_append] using orderByJob

end RustM4.SourceAdmission.SourceBranches.Expansion
