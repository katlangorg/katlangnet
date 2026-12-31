import Proofs.M4.Bodies
import Proofs.M4.ListedMembers
import Proofs.M4.ShellRecords
import Proofs.M4.SlotCount
import Relations.M4.Reservation

/-! An arm in the returned body table was stored before the document or
translates a clause of one of its groups. Follow every slot of the table
through the declaration pass, whether or not a declaration reaches it.
The two writes that store an arm append to the list they find, so a slot
edited more than once keeps all of its earlier records. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Lowering ParserRoom RustM2

namespace SourceArmOrigins

private def Every (P : graph.Arm → Prop) (g : graph.Graph) : Prop :=
  ∀ a ∈ g.bodies.val, ∀ b ∈ a.arms.val, P b

/-- Every arm that these clauses can produce satisfies the property. The
body that receives the arm and the name of the group do not matter. -/
private def Makes (P : graph.Arm → Prop) (r : lower.Region) (cs : List raw.Clause) : Prop :=
  ∀ c ∈ cs, ∀ b, lower.Region.arm r c = .ok b → P b

variable {P : graph.Arm → Prop} {r : lower.Region} {tree : raw.Tree} {g h : graph.Graph}
  {i owner : graph.Instance} {text : Slice U16}

private theorem Every.same (ok : Every P g) (table : h.bodies = g.bodies) : Every P h := by
  unfold Every
  rwa [table]

private theorem Every.names (ok : Every P g) (names : graph.Names) :
    Every P {g with names} := ok

private theorem Every.scalar {n x p} (ok : Every P g)
    (call : graph.Graph.expression g x p = .ok (n,h)) : Every P h :=
  ok.same (SlotCount.scalar call)

private theorem Every.single {n x} (ok : Every P g)
    (call : graph.Graph.single g x = .ok (n,h)) : Every P h :=
  ok.same (SlotCount.single call)

private theorem Every.slot {k} (ok : Every P g)
    (call : graph.Graph.slot g k = .ok (i,h)) : Every P h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  intro a mem
  change a ∈ table.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact ok a old
  intro b hit
  cases hit

private theorem Every.edit {a back} (ok : Every P g)
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (arms : (∀ u ∈ a.arms.val, P u) → ∀ u ∈ b.arms.val, P u) : Every P (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  intro x mem
  simp only [put,RustM3.write_val] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact ok x old
  exact arms (ok a (List.mem_of_getElem? read))

private theorem Every.declare {p m} (ok : Every P g)
    (call : graph.Graph.declare g p = .ok (m,h)) : Every P h := by
  unfold graph.Graph.declare at call
  obtain ⟨members,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have listed : Every P {g with members} := ok
  exact listed.edit edit {a with properties} id

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) : h.bodies = g.bodies := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    rfl
  | cons p tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    have same := ih more call
    exact same

/-- Each target allocates a helper and a projection with no arms, then
edits other fields of those two slots. -/
private theorem Every.projections {source sigId} {it : Cursor raw.Pattern} {xs}
    (ok : Every P g) (rest : Rest it.iter xs) (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner source text g sigId = .ok h) :
    Every P h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,helper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,bindAt,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,result,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,wrapAt,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    have read := (((ok.names names).slot helper).scalar value).single bundle
    have unpacked := read.edit bindAt {binding with
      parameters := sigId,output,assignment := some (.Helper sigId it.count)} id
    have applied := (((unpacked.slot projection).scalar callee).scalar arg).single args
    have projected := ((applied.scalar invoke).single result).edit wrapAt {wrapper with
      output := rows,assignment := some (.Projection source.body it.count)} id
    rw [List.length_cons] at bound
    exact ih (it := j) (projected.declare publish) more (by omega) call

private theorem Every.assignment {source} {ps : Slice raw.Pattern} (ok : Every P g)
    (call : lower.Region.assignment r owner source ps text g = .ok h) : Every P h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,unpack,call⟩ := returned call
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at unpack
  obtain ⟨⟨_,_⟩,read,unpack⟩ := returned unpack
  obtain ⟨⟨_,_⟩,contents,unpack⟩ := returned unpack
  obtain ⟨_,_,items⟩ := returned unpack
  have table := (SlotCount.signature items).trans
    ((SlotCount.signature contents).trans (captures (rest_start _) read))
  exact (ok.same table).projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    (rest_start _) (by simp) call

private theorem stored {xs ys : Vec graph.Arm} {b : graph.Arm}
    (push : alloc.vec.Vec.push xs b = .ok ys) (new : P b) (old : ∀ u ∈ xs.val, P u) :
    ∀ u ∈ ys.val, P u := by
  intro u mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with prior | rfl
  · exact old u prior
  exact new

private theorem Every.branches {it : Iter raw.Clause} {cs family} (ok : Every P g)
    (made : Makes P r cs) (rest : Rest it cs)
    (call : lower.Region.family_loop it r g family = .ok h) : Every P h := by
  induction cs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons c tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨b,arm,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨shell,_⟩,group,call⟩ := returned call
    obtain ⟨arms,push,call⟩ := returned call
    have tagged := ok.edit own {branch with kind := .Branch} id
    have next := tagged.edit group {shell with arms}
      (stored push (made c (List.mem_cons_self ..) b arm))
    exact ih next (fun x mem => made x (List.mem_cons_of_mem _ mem)) more call

/-- An ordinary group stores its first clause in that clause's own body.
A conditional group stores all of them in a new shell. -/
private theorem Every.family {cs} (ok : Every P g) (made : Makes P r cs.branches.val)
    (call : lower.Region.family r owner cs text g = .ok h) : Every P h := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have front : head ∈ cs.branches.val :=
      List.mem_of_getElem? (i := 0) (by simpa [fetch] using read)
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨b,arm,call⟩ := returned call
      obtain ⟨arms,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
      cases Result.ok_injective call
      have body := ok.edit edit {a with kind := .Written,parameters,arms}
        (stored push (made head front b arm))
      exact (body.names names).declare publish
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,branches,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    cases Result.ok_injective call
    have shell := (ok.slot slot).branches (by simpa only [deref_val] using made)
      (rest_start _) branches
    exact (shell.names names).declare publish

private theorem Every.members {it : Iter raw.Declaration} {ds} (ok : Every P g)
    (made : ∀ cs ∈ tree.groups.val, Makes P r cs.branches.val) (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Every P h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
      exact ih ((ok.names names).declare publish) more call
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have holder := (ok.names names).edit edit {a with assignment := some (.Holder row)} id
      exact ih ((holder.declare publish).assignment enter) more call
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        exact ih (ok.family (made cs (List.mem_of_getElem? selected)) group) more call

private theorem Every.owners {it : Cursor raw.Scope} {ss} (ok : Every P g)
    (made : ∀ cs ∈ tree.groups.val, Makes P r cs.branches.val) (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) : Every P h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact ih (it := j) (ok.members made (rest_start _) step) tail (by omega) call

/-- With room for the raw address, the sum is exact and never saturates. -/
private theorem translated {c : raw.Clause} {b : graph.Arm} (room : Room r.bodies c.body)
    (call : lower.Region.arm r c = .ok b) : Edge r.bodies c.body b.body := by
  unfold lower.Region.arm at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,body,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨_,again,edge⟩ := body_at r c.body room
  cases Result.ok_injective (again.symm.trans body)
  exact edge

end SourceArmOrigins

open SourceArmOrigins

/-- An arm stored in the returned graph is an earlier record or leads to
the translated address of a raw body that is not a deconstruction holder.
The statement covers the whole table and puts no condition on the arms
and holders that were there before. -/
theorem source_arm_origins {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16}
    {d : raw.Document} {cap : Usize} {profile : reader.Profile}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    ∀ a ∈ h.bodies.val, ∀ b ∈ a.arms.val,
      (∃ old ∈ g.bodies.val, b ∈ old.arms.val) ∨
        ∃ x : raw.Body, Shells.Free d.tree x.val ∧ Edge (baseOf unit g).bodies x b.body := by
  obtain ⟨u,_,_,_,_,_,count,_,_,_,empty,keep,_,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have start : Every (fun b => (∃ old ∈ g.bodies.val, b ∈ old.arms.val) ∨
      ∃ x : raw.Body, Shells.Free d.tree x.val ∧ Edge (baseOf unit g).bodies x b.body) u := by
    intro a mem b hit
    obtain ⟨j,atSlot⟩ := List.mem_iff_getElem?.mp mem
    by_cases old : j < g.bodies.val.length
    · rw [keep j old] at atSlot
      exact .inl ⟨a,List.mem_of_getElem? atSlot,hit⟩
    have high := (List.getElem?_eq_some_iff.mp atSlot).choose
    have inside : j - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨_,shell,blank⟩ := empty _ _ (List.getElem?_eq_getElem inside)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt old)] at shell
    cases Option.some.inj (shell.symm.trans atSlot)
    rw [blank.2.2.1] at hit
    cases hit
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  refine start.owners ?_ rest (by simp [enumerated]) pass
  intro cs group c clause b made
  have free := (Shells.links read).1.arms cs group c clause
  exact .inr ⟨c.body,free,
    translated ((Nat.add_le_add_left free.1.le _).trans fit.slots.addresses) made⟩

end RustM4.SourceAdmission
