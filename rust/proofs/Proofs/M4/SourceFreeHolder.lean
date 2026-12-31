import Proofs.M4.Bodies
import Proofs.M4.ListedMembers
import Proofs.M4.ShellAddresses
import Proofs.M4.SlotCount
import Relations.M4.Reservation

/-! Lowering marks a raw scope as a holder only when an assignment uses
it for the right side. Follow one other scope through the declaration
pass. Every edit keeps its empty assignment field, and the helper and
projection of each target receive slots of their own. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Lowering RustM2 ParserRoom

namespace SourceFreeHolder

open Lowering.SlotCount (signature scalar single)

/-- The body at one fixed address has no assignment. Its kind, parameters,
arms and properties may still change. -/
private def Clear (n : Nat) (g : graph.Graph) : Prop :=
  ∃ a, g.bodies.val[n]? = some a ∧ a.assignment = none

variable {r : lower.Region} {n : Nat} {g h : graph.Graph} {i owner : graph.Instance}
  {text : Slice U16}

private theorem Clear.names (ok : Clear n g) (names : graph.Names) :
    Clear n {g with names} := ok

private theorem Clear.same (ok : Clear n g) (eq : h.bodies = g.bodies) : Clear n h := by
  rwa [Clear,eq]

private theorem Clear.slot {k} (ok : Clear n g)
    (call : graph.Graph.slot g k = .ok (i,h)) : Clear n h ∧ i.val ≠ n := by
  obtain ⟨a,read,clean⟩ := ok
  have low := (List.getElem?_eq_some_iff.mp read).choose
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨⟨a,?_,clean⟩,Nat.ne_of_gt low⟩
  change table.val[n]? = some a
  rwa [Host.pushedAny push,List.getElem?_append_left low]

-- An edit can reach the tracked body itself, as an owner or a clause.
-- It must then return the field it read from that slot.
private theorem Clear.edit {a back} (ok : Clear n g)
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (keep : i.val = n → b.assignment = a.assignment) : Clear n (back b) := by
  obtain ⟨hit,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  obtain ⟨x,read,clean⟩ := ok
  by_cases same : i.val = n
  · subst n
    cases Option.some.inj (read.symm.trans hit)
    exact ⟨b,put_self hit b,(keep rfl).trans clean⟩
  exact ⟨x,by simpa [put,RustM3.write_val,same] using read,clean⟩

private theorem Clear.declare {p m} (ok : Clear n g)
    (call : graph.Graph.declare g p = .ok (m,h)) : Clear n h := by
  unfold graph.Graph.declare at call
  obtain ⟨members,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact Clear.edit (g := {g with members}) ok edit {a with properties} fun _ => rfl

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) : h.bodies = g.bodies := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl
  | cons p tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih (g := {g with names}) more call

private theorem unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    h.bodies = g.bodies := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (signature call).trans ((signature inner).trans (captures (rest_start _) read))

private theorem Clear.projections {source sigId} {it : Cursor raw.Pattern} {xs}
    (ok : Clear n g) (rest : Rest it.iter xs) (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner source text g sigId = .ok h) :
    Clear n h := by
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
    obtain ⟨first,apart⟩ := (ok.names names).slot helper
    have read := first.same ((single bundle).trans (scalar value))
    have marked := read.edit bindAt {binding with
      parameters := sigId,output,assignment := some (.Helper sigId it.count)} (absurd · apart)
    obtain ⟨next,beyond⟩ := marked.slot projection
    have sent := next.same ((single result).trans ((scalar invoke).trans
      ((single args).trans ((scalar arg).trans (scalar callee)))))
    have placed := sent.edit wrapAt {wrapper with
      output := rows,assignment := some (.Projection source.body it.count)} (absurd · beyond)
    rw [List.length_cons] at bound
    exact ih (it := j) (placed.declare publish) more (by omega) call

private theorem Clear.assignment {source} {ps : Slice raw.Pattern} (ok : Clear n g)
    (call : lower.Region.assignment r owner source ps text g = .ok h) : Clear n h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  exact (ok.same (unpack setup)).projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    (rest_start _) (by simp) call

private theorem Clear.arms {it : Iter raw.Clause} {xs family} (ok : Clear n g)
    (rest : Rest it xs) (call : lower.Region.family_loop it r g family = .ok h) :
    Clear n h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons c tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := ok.edit branch {a with kind := .Branch} fun _ => rfl
    exact ih (first.edit group {b with arms} fun _ => rfl) more call

private theorem Clear.family {cs} (ok : Clear n g)
    (call : lower.Region.family r owner cs text g = .ok h) : Clear n h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨arms,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
      cases Result.ok_injective call
      have step := ok.edit edit {a with kind := .Written,parameters,arms} fun _ => rfl
      exact (step.names names).declare publish
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,branches,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    cases Result.ok_injective call
    have step := (ok.slot slot).1.arms (rest_start _) branches
    exact (step.names names).declare publish

/-- Each listed holder has an exact translated address, other than `n`. -/
private def Away (r : lower.Region) (n : Nat) (ds : List raw.Declaration) : Prop :=
  ∀ serial row targets (b : raw.Body), .Assignment serial row targets b ∈ ds →
    Room r.bodies b ∧ r.bodies.val + b.val ≠ n

private theorem Clear.members {tree} {it : Iter raw.Declaration} {ds} (ok : Clear n g)
    (away : Away r n ds) (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Clear n h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    have later : Away r n ds := fun _ _ _ _ mem => away _ _ _ _ (List.mem_cons_of_mem _ mem)
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      exact ih ((ok.names names).declare store) later more call
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,place,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      obtain ⟨room,apart⟩ := away _ _ _ _ (List.mem_cons_self ..)
      obtain ⟨_,again,edge⟩ := body_at r body room
      cases Result.ok_injective (again.symm.trans place)
      have held := (ok.names names).edit edit {a with assignment := some (.Holder row)}
        fun eq => absurd (edge.symm.trans eq) apart
      exact ih ((held.declare store).assignment enter) later more call
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        exact ih (ok.family group) later more call

private theorem Clear.owners {tree} {it : Cursor raw.Scope} {ss} (ok : Clear n g)
    (away : ∀ s ∈ ss, Away r n s.declarations.val)
    (rest : Rest it.iter ss) (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) : Clear n h := by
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
    exact ih (it := j) (ok.members (away s (List.mem_cons_self ..)) (iterates s.declarations) step)
      (fun _ mem => away _ (List.mem_cons_of_mem _ mem)) tail (by omega) call

end SourceFreeHolder

open SourceFreeHolder in
/-- A raw scope outside the holder addresses has a body with no
assignment in the returned graph. Each holder translates exactly, so
its tag cannot reach this slot. -/
theorem source_free_holder {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16}
    {d : raw.Document} {x : raw.Body} {j : graph.Instance}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (free : Shells.Free d.tree x.val) (pos : Edge (baseOf unit g).bodies x j) :
    ∃ a, h.bodies.val[j.val]? = some a ∧ a.assignment = none := by
  obtain ⟨u,_,_,_,_,_,_,_,_,_,empty,_,_,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,loop,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  obtain ⟨a,hit,blank⟩ := empty x.val _ (List.getElem?_eq_getElem free.1)
  have start : Clear j.val u := ⟨a,by rw [pos]; exact hit,blank.2.2.2.2⟩
  refine start.owners ?_ (iterates d.tree.bodies) (by simp [enumerated]) loop
  intro s seen serial row targets b mem
  have held : b.val ∈ Shells.cells d.tree := List.mem_flatMap.mpr
    ⟨s,seen,List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩⟩
  have apart : b.val ≠ x.val := fun eq => free.2 (eq ▸ held)
  cases fit.members s seen _ mem with
  | assignment _ _ low =>
    refine ⟨(Nat.le_of_lt low).trans fit.slots.addresses,?_⟩
    rw [pos]
    omega

end RustM4.SourceAdmission
