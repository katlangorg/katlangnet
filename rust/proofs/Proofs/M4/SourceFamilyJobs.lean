import Proofs.M4.Family
import Proofs.M4.DiscoverSuffix

/-! A group of clauses declares one member. An ordinary group leads to
the body of its only clause, which is a written destination already. A
conditional leads to the shell reserved at the old end of the body
table. Discovery visits that shell once, finds no opens and requests
every arm. Later declarations may extend the graph, so only the fields
that a family's contents read are carried over. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering

variable {r : lower.Region} {owner : graph.Instance} {cs : raw.Clauses}
  {head : raw.Clause} {t : Slice U16} {g h : graph.Graph}

private theorem destinations {xs : List raw.Clause} {bs : List graph.Arm}
    (pairs : List.Forall₂ (WrittenArm r) xs bs) :
    List.Forall₂ (Edge r.bodies) (xs.map (·.body)) (bs.map (·.body)) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact pairs.imp fun _ _ arm => arm.1

/-- The member inserted by a conditional names the slot it reserved.
Marking the arms and publishing the member leave its opens at zero. -/
private theorem reserved_shell {m : graph.Member} {n : graph.Name} {id : graph.Instance}
    (ready : Available r t g owner cs head) (tag : cs.grouping = .Conditional)
    (call : lower.Region.family r owner cs t g = .ok h) (order : Appends g h owner [m])
    (member : h.members.val[m.val]? = some (named r owner cs head n id)) :
    id.val = g.bodies.val.length ∧ ∃ b, h.bodies.val[id.val]? = some b ∧ b.opens = 0#usize := by
  obtain ⟨_,front⟩ := ready.first
  have space : g.bodies.val.length < Usize.max := by simpa [tag,extra] using ready.room
  obtain ⟨v,push,eq⟩ := slot g .Family space
  obtain ⟨u,run,all⟩ :=
    assemble (iterates cs.branches) (at_end eq) ready.addresses (by simp [unused])
  rw [lower.Region.family,firstClause front,bind_ok] at call
  simp [tag,push,core.slice.Slice.iter,lower.Region.locate,Heads.atSite] at call
  simp at run
  rw [run,bind_ok] at call
  obtain ⟨⟨k,y⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  have seen := List.getElem?_eq_getElem ready.hasOwner
  have away : owner ≠ alloc.vec.Vec.len g.bodies := fun same =>
    ready.hasOwner.ne (by simpa using congrArg UScalar.val same)
  have early := all.prior owner _ (by
    rw [reserved,eq,List.getElem?_append_left ready.hasOwner]
    exact seen) away
  have plain (a : graph.Algorithm) :
      (mark r cs.branches.val owner a).properties = a.properties := by
    unfold mark
    split <;> rfl
  have table : u.members = g.members := by rw [all.frame]; rfl
  obtain ⟨last,w,again,add⟩ := declare (g := {u with names := y})
    (p := ⟨owner,k,some ⟨r.unit,head.name⟩,alloc.vec.Vec.len g.bodies,cs.public,
      Heads.At r cs.marker⟩) early (by simpa [table] using ready.members)
    (by rw [plain]; exact (ready.counted owner _ seen).trans_lt ready.members)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (again.symm.trans write))
  obtain ⟨_,published,list⟩ := add.owner
  obtain ⟨_,found,props⟩ := order owner _ seen
  cases Option.some.inj (published.symm.trans found)
  have key : last = m := by simpa [plain] using list.symm.trans props
  subst key
  rw [add.members,add.key,List.getElem?_concat_length] at member
  have target : alloc.vec.Vec.len g.bodies = id :=
    congrArg graph.Property.body (Option.some.inj member)
  subst target
  obtain ⟨_,_,shell,_⟩ := all.root
  exact ⟨by simp,_,(add.other _ away.symm).trans shell,rfl⟩

theorem source_family_jobs (empty : Ownership.containsRows g 0#usize [])
    (ready : Lowering.Available r t g owner cs head)
    (call : lower.Region.family r owner cs t g = .ok h) :
    ∃ m, Appends g h owner [m] ∧
      ∀ z : graph.Graph, Keeps h.rows.val z.rows.val → Keeps h.members.val z.members.val →
        (∀ (j : graph.Instance) q, g.bodies.val.length ≤ j.val →
          h.bodies.val[j.val]? = some q →
            ∃ w, z.bodies.val[j.val]? = some w ∧ w.opens = q.opens ∧
              w.arms = q.arms ∧ w.kind = q.kind) →
        ∃ (ids : List graph.Instance) (rs : List Record),
          List.Forall₂ (Edge r.bodies) (cs.branches.val.map (·.body)) ids ∧
          (∀ x ∈ rs, Written z x) ∧ (rs.map Record.head).Nodup ∧
          (∀ j ∈ rs.map Record.head, Since g j ∧ ¬ Since h j) ∧
          (propJob z m :: rs.flatMap Record.below).Perm
            (ids.map Job.body ++ rs.map Record.head) := by
  obtain ⟨_,same,done⟩ := Lowering.family ready
  cases Result.ok_injective (same.symm.trans call)
  obtain ⟨m,n,id,a,order,member,_,read,⟨arms,shape⟩,_⟩ := done.exactMember
  refine ⟨m,order,fun z rows members bodies => ⟨a.arms.val.map (·.body),?_⟩⟩
  have first : propJob z m = .body id := by simp [propJob,members _ _ member,named]
  cases tag : cs.grouping with
  | Ordinary =>
    rw [tag] at shape
    obtain ⟨_,x,single,here,_⟩ := shape
    exact ⟨[],destinations arms,by simp,by simp,by simp,by simp [first,single,here]⟩
  | Conditional =>
    rw [tag] at shape
    obtain ⟨fresh,b,again,opens⟩ := reserved_shell ready tag call order member
    cases Option.some.inj (read.symm.trans again)
    obtain ⟨w,held,atOpens,atArms,atKind⟩ := bodies id a fresh.ge read
    obtain ⟨row,zero,blank⟩ := empty
    have kept : z.rows.val[0]? = some row := rows _ _ (by rw [done.tables.2.1]; exact zero)
    have below : contents z w = (a.arms.val.map (·.body)).map Job.body := by
      simp [contents,atKind,shape.1,atOpens,atArms,opens,rowJobs,kept,blank,armJob]
    refine ⟨[⟨.body id,contents z w,1⟩],destinations arms,?_,by simp,?_,?_⟩
    · simpa using Written.body held
    · simp [Since,fresh,done.size,tag,extra]
    · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
        first,below]
      exact (List.perm_append_singleton _ _).symm

end RustM4.SourceAdmission
