import Proofs.M4.ListedMembers
import Proofs.M4.SlotCount

/-! A document may be appended while an earlier clause is waiting.
Keep the whole sequence of pending flags and count only the fresh
slots. Member registration can allocate bodies beyond the parsed scopes. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceAppendPending

open Access.Root
open Lowering.SlotCount (signature scalar single)

private def Grows (g h : graph.Graph) : Prop :=
  ∃ n, h.bodies.val.map graph.Algorithm.pending =
    g.bodies.val.map graph.Algorithm.pending ++ List.replicate n false

variable {g h k : graph.Graph}

private theorem Grows.same (eq : h.bodies = g.bodies) : Grows g h :=
  ⟨0,by simp [eq]⟩

private theorem Grows.names (step : Grows g h) (names : graph.Names) :
    Grows g {h with names := names} := step

private theorem Grows.trans (first : Grows g h) (next : Grows h k) : Grows g k := by
  obtain ⟨m,left⟩ := first
  obtain ⟨n,right⟩ := next
  exact ⟨m + n,by rw [right,left,List.append_assoc,List.replicate_add]⟩

/-- A successful push already determines the new vector, with no capacity premise. -/
private theorem newSlot {kind i} (call : graph.Graph.slot g kind = .ok (i,h)) : Grows g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨1,by simp [Host.pushedAny push]⟩

/-- Check the flag against the value read from the very slot being written. -/
private theorem edited {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) (keep : b.pending = a.pending) : Grows g (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  obtain ⟨lt,atSlot⟩ := List.getElem?_eq_some_iff.mp read
  have bound : i.val < (g.bodies.val.map graph.Algorithm.pending).length := by simpa using lt
  refine ⟨0,?_⟩
  simp only [Lowering.put,RustM3.write_val,List.map_set,List.replicate_zero,List.append_nil]
  rw [keep,← atSlot,← List.getElem_map graph.Algorithm.pending (h := bound),List.set_getElem_self]

private theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Grows g h := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact edited edit {a with properties := v} rfl

/- The first pass returns only names and nodes. The next three take
a graph but write only row, link, name and pattern tables. -/
private abbrev Unchanged (g : graph.Graph) :=
  Returns (fun h : graph.Graph => h.bodies = g.bodies)

private abbrev Collected (g : graph.Graph) :=
  Returns (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.bodies = g.bodies)

private theorem bundles {u i i1 i2 i3 i4} :
    ∀ it g, Unchanged g (lower.append_loop1 it g u i i1 i2 i3 i4) := by
  apply lower.append_loop1.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Unchanged g (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some items =>
    obtain ⟨_,add,call⟩ := returned call
    unfold lower.Region.bundle at add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨rows,_,add⟩ := returned add
    cases Result.ok_injective add
    exact ih _ {g with rows} _ call

private theorem links {u i i1 i2 i3 i4} :
    ∀ it g, Unchanged g (lower.append_loop2 it g u i i1 i2 i3 i4) := by
  apply lower.append_loop2.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Unchanged g (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some items =>
    obtain ⟨_,add,call⟩ := returned call
    unfold lower.Region.links at add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨links,_,add⟩ := returned add
    cases Result.ok_injective add
    exact ih _ {g with links} _ call

private theorem patternItems {r text doc} :
    ∀ it g ps, Collected g (lower.Region.pattern_list_loop it r text doc g ps) := by
  apply lower.Region.pattern_list_loop.fixpoint_induct r text doc
    (motive := fun loop => ∀ it g ps, Collected g (loop it g ps))
  · frame_admissible
  intro loop ih it g ps out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some p =>
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih _ {g with names} _ _ call

private theorem patterns {text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4} :
    ∀ it g, Unchanged g (lower.append_loop3 it text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 g
      u i i1 i2 i3 i4) := by
  apply lower.append_loop3.fixpoint_induct text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Unchanged g (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; rfl
  | some items =>
    obtain ⟨_,add,call⟩ := returned call
    unfold lower.Region.pattern_list at add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨⟨_,_⟩,built,add⟩ := returned add
    obtain ⟨⟨_,_⟩,stored,add⟩ := returned add
    cases Result.ok_injective add
    exact (ih _ _ _ call).trans ((signature stored).trans (patternItems _ _ _ _ built))

/-- Each parsed scope gets a fresh slot before any declaration is visited. -/
private theorem scopes {u i i1 i2 i3 i4} :
    ∀ it g, Returns (Grows g) (lower.append_loop4 it g u i i1 i2 i3 i4) := by
  apply lower.append_loop4.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact .same rfl
  | some scope =>
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
    obtain ⟨opens,_,call⟩ := returned call
    obtain ⟨output,_,call⟩ := returned call
    have put := edited edit {a with block := scope.written_block, opens, output} rfl
    exact ((newSlot fresh).trans put).trans (ih _ _ _ call)

private theorem captures {r text} :
    ∀ it g ps, Collected g (lower.Region.unpack_loop it r text g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r text
    (motive := fun loop => ∀ it g ps, Collected g (loop it g ps))
  · frame_admissible
  intro loop ih it g ps out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some p =>
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih _ {g with names} _ _ call

private theorem unpack {r xs text id} (call : lower.Region.unpack r xs text g = .ok (id,h)) :
    h.bodies = g.bodies := by
  unfold lower.Region.unpack at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (signature call).trans ((signature inner).trans (captures _ _ _ _ read))

set_option maxHeartbeats 800000 in
/-- Each assignment target allocates a helper and a projection. The
intervening expressions and single-row bundles leave the table intact. -/
private theorem targets {r owner src text sigId} :
    ∀ it g, Returns (Grows g) (lower.Region.assignment_loop it r owner src text g sigId) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text sigId
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact .same rfl
  | some pair =>
    obtain ⟨index,target⟩ := pair
    cases target <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,helper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,result,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    have read := (single bundle).trans (scalar value)
    have bind := edited editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId index)} rfl
    have first := ((newSlot helper).trans (.same read)).trans bind
    have operands := (single args).trans ((scalar arg).trans (scalar callee))
    have body := (single result).trans ((scalar invoke).trans operands)
    have put := edited editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body index)} rfl
    have second := ((newSlot projection).trans (.same body)).trans put
    exact (first.trans second).trans ((declared stored).trans (ih _ _ _ call))

private theorem assignment {r owner src xs text}
    (call : lower.Region.assignment r owner src xs text g = .ok h) : Grows g h := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (Grows.same (unpack setup)).trans (targets _ _ _ call)

private theorem branches {r family} :
    ∀ it g, Returns (Grows g) (lower.Region.family_loop it r g family) := by
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact .same rfl
  | some branch =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,arm,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := edited arm {a with kind := .Branch} rfl
    have next := edited group {b with arms} rfl
    exact (first.trans next).trans (ih _ _ _ call)

/-- Ordinary clauses update an existing head. A conditional group also
reserves a family slot before visiting its arms. -/
private theorem family {r owner cs text}
    (call : lower.Region.family r owner cs text g = .ok h) : Grows g h := by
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
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have put := edited edit {a with kind := .Written, parameters, arms} rfl
      exact (put.names names).trans (declared stored)
    · obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have built := (newSlot fresh).trans (branches _ _ _ added)
      exact (built.names names).trans (declared stored)

private theorem members {r owner text tree} :
    ∀ it g, Returns (Grows g) (lower.Region.members_loop it r owner text tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner text tree
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact .same rfl
  | some d =>
    cases d with
    | Property =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact (declared stored).trans (ih _ _ _ call)
    | Assignment serial row targets body =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have held := edited edit {a with assignment := some (.Holder row)} rfl
      exact (held.trans (declared stored)).trans ((assignment added).trans (ih _ _ _ call))
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        exact (family added).trans (ih _ _ _ call)

private theorem owners {text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5} :
    ∀ it g, Returns (Grows g) (lower.append_loop5 it text g u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact .same rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,visit,call⟩ := returned call
    unfold lower.Region.members at visit
    obtain ⟨_,_,visit⟩ := returned visit
    exact (members _ _ _ visit).trans (ih _ _ _ call)

private theorem appended {unit text d r}
    (call : lower.append unit text d g = .ok (r,h)) : Grows g h := by
  unfold lower.append at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨names,nodes⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rows,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,chains,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨base,heads,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,fresh,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,added,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have initial : base.bodies = g.bodies :=
    (patterns _ _ _ heads).trans
      ((links _ _ _ chains).trans (bundles _ {g with names, nodes} _ rows))
  exact (Grows.same initial).trans ((scopes _ _ _ fresh).trans (owners _ _ _ added))

end SourceAppendPending

theorem source_append_pending {unit : graph.Unit} {text : Slice U16} {d : raw.Document}
    {g h : graph.Graph} {r : lower.Region}
    (call : lower.append unit text d g = .ok (r,h)) :
    g.bodies.val.length ≤ h.bodies.val.length ∧
    h.bodies.val.map (fun b => b.pending) =
      g.bodies.val.map (fun b => b.pending) ++
        List.replicate (h.bodies.val.length - g.bodies.val.length) false := by
  obtain ⟨n,flags⟩ := SourceAppendPending.appended call
  have len := congrArg List.length flags
  simp only [List.length_map,List.length_append,List.length_replicate] at len
  refine ⟨by omega,?_⟩
  rw [show h.bodies.val.length - g.bodies.val.length = n by omega]
  exact flags

end RustM4.SourceAdmission
