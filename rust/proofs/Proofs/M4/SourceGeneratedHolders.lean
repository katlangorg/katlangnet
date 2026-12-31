import Proofs.M4.ImportCapture
import Proofs.M4.PhysicalOrder

/-! Only the body of a written assignment becomes a holder. The budget
places that body in the translated interval, so no slot allocated by
the declaration pass can be one. Earlier documents and the translated
interval may contain any number of holders. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Lowering RustM2

namespace SourceGeneratedHolders

open Access.Placement (Holder)
open Access.Root
open SlotCount (scalar single)

/-- Past the cut a step may lose a holder but never adds one. An absent
address holds nothing, so no bound on the table's length is needed. -/
private def Quiet (cut : Nat) (g h : graph.Graph) : Prop :=
  ∀ j, cut ≤ j → Holder h j → Holder g j

variable {cut : Nat} {g h v : graph.Graph} {i owner : graph.Instance}
  {r : lower.Region} {text : Slice U16}

private theorem Quiet.trans (first : Quiet cut g h) (next : Quiet cut h v) : Quiet cut g v :=
  fun j past held => first j past (next j past held)

private theorem Quiet.same (eq : h.bodies = g.bodies) : Quiet cut g h := by
  rintro j _ ⟨k,held⟩
  exact ⟨k,eq ▸ held⟩

private theorem Quiet.names (step : Quiet cut g h) (names : graph.Names) :
    Quiet cut g {h with names} := step

private theorem Quiet.slot {kind} (call : graph.Graph.slot g kind = .ok (i,h)) :
    Quiet cut g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rintro j _ ⟨k,tag⟩
  change table.val[j]?.bind _ = _ at tag
  rw [Host.pushedAny push] at tag
  by_cases old : j < g.bodies.val.length
  · rw [List.getElem?_append_left old] at tag
    exact ⟨k,tag⟩
  rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at tag
  obtain ⟨_,read,held⟩ := Option.bind_eq_some_iff.mp tag
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? read)
  cases held

/-- An edit before the cut is free. Past it the new record may be a
holder only through the tag of the old one. -/
private theorem Quiet.edit {a back} (call : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm)
    (tag : cut ≤ i.val → ∀ k, b.assignment = some (.Holder k) → a.assignment = some (.Holder k)) :
    Quiet cut g (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  rintro j past ⟨k,held⟩
  by_cases same : i.val = j
  · subst j
    rw [put_self read b] at held
    exact ⟨k,by rw [read]; exact tag past k held⟩
  rw [put,RustM3.write_val,List.getElem?_set_ne same] at held
  exact ⟨k,held⟩

private theorem Quiet.declare {p m} (call : graph.Graph.declare g p = .ok (m,h)) :
    Quiet cut g h := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact Quiet.edit edit {a with properties := v} fun _ _ => id

/-- Unpacking adds names and patterns. The size bound leaves no room
for a new body, and every record that was present is still there. -/
private theorem Quiet.unpack {xs sigId}
    (call : lower.Region.unpack r xs text g = .ok (sigId,h)) : Quiet cut g h := by
  have step := Configured.Absent.Growth.unpack call
  have size := step.fits
  have nodes := step.adds.nodes
  unfold Configured.Absent.size at size
  rintro j _ ⟨k,tag⟩
  obtain ⟨_,read,held⟩ := Option.bind_eq_some_iff.mp tag
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  have old := List.getElem?_eq_getElem (show j < g.bodies.val.length by omega)
  cases Option.some.inj ((SourceImage.Imported.Stored.unpack old call).symm.trans read)
  exact ⟨k,Option.bind_eq_some_iff.mpr ⟨_,old,held⟩⟩

/-- Each target allocates and tags a helper and a projection. The rows
and terms between them do not touch the bodies. -/
private theorem targets {src sigId} :
    ∀ it g, Returns (Quiet cut g) (lower.Region.assignment_loop it r owner src text g sigId) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text sigId
    (motive := fun loop => ∀ it g, Returns (Quiet cut g) (loop it g))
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
    have bind := Quiet.edit (cut := cut) editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId index)} fun _ _ => nofun
    have first := ((Quiet.slot helper).trans (.same read)).trans bind
    have operands := (single args).trans ((scalar arg).trans (scalar callee))
    have body := (single result).trans ((scalar invoke).trans operands)
    have put := Quiet.edit (cut := cut) editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body index)} fun _ _ => nofun
    have second := ((Quiet.slot projection).trans (.same body)).trans put
    exact (first.trans second).trans ((Quiet.declare stored).trans (ih _ _ _ call))

private theorem Quiet.assignment {src xs}
    (call : lower.Region.assignment r owner src xs text g = .ok h) : Quiet cut g h := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (Quiet.unpack setup).trans (targets _ _ _ call)

private theorem branches {family} :
    ∀ it g, Returns (Quiet cut g) (lower.Region.family_loop it r g family) := by
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ it g, Returns (Quiet cut g) (loop it g))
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
    have first := Quiet.edit (cut := cut) arm {a with kind := .Branch} fun _ _ => id
    have next := Quiet.edit (cut := cut) group {b with arms} fun _ _ => id
    exact (first.trans next).trans (ih _ _ _ call)

/-- Clauses change kinds, parameters and arms. A holder that is also a
clause body keeps its tag. -/
private theorem Quiet.family {cs}
    (call : lower.Region.family r owner cs text g = .ok h) : Quiet cut g h := by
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
      have put := Quiet.edit (cut := cut) edit
        {a with kind := .Written, parameters, arms} fun _ _ => id
      exact (put.names names).trans (.declare stored)
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,added,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have built := (Quiet.slot fresh).trans (branches (cut := cut) _ _ _ added)
    exact (built.names names).trans (.declare stored)

/-- Saturation can only lower the address of a body. -/
private theorem address {b : raw.Body} (call : lower.Region.body r b = .ok i) :
    i.val ≤ r.bodies.val + b.val := by
  simp [lower.Region.body,lift] at call
  subst i
  rw [Structural.saturated]
  exact Nat.min_le_right _ _

/-- The only holder tag is written at the body of an assignment, which
the budget keeps below the cut. -/
private theorem members {tree} {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (valid : ∀ p ∈ ds, ValidMember r text tree cut p)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Quiet cut g h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    cases d with
    | Property =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact (Quiet.declare stored).trans (ih more tail call)
    | Assignment serial row targets body =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,slot,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      cases head with
      | assignment _ _ room =>
        have held := Quiet.edit edit {a with assignment := some (.Holder row)}
          fun past => absurd ((address slot).trans_lt room) (Nat.not_lt_of_le past)
        exact (held.trans (.declare stored)).trans
          ((Quiet.assignment added).trans (ih more tail call))
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        exact (Quiet.family added).trans (ih more tail call)

private theorem owners {tree} {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (valid : ∀ s ∈ ss, ∀ p ∈ s.declarations.val, ValidMember r text tree cut p)
    (call : declareAt r text tree it g = .ok h) : Quiet cut g h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl
  | cons s ss ih =>
    obtain ⟨j,read,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    rw [List.length_cons] at bound
    exact (members (iterates s.declarations) head step).trans
      (ih (it := j) more (by omega) tail call)

end SourceGeneratedHolders

open SourceGeneratedHolders

/-- A body generated by the declaration pass is never a holder. The
bodies before the cut are the earlier graph and the parsed scopes. -/
theorem source_generated_holders {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16}
    {d : raw.Document}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    ∀ j, g.bodies.val.length + d.tree.bodies.val.length ≤ j →
      ¬Access.Placement.Holder h j := by
  obtain ⟨u,_,_,_,_,_,len,_,_,_,_,_,_,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  intro j past held
  obtain ⟨_,tag⟩ := owners rest (by simp [enumerated]) fit.members pass j past held
  rw [List.getElem?_eq_none (len.trans_le past)] at tag
  cases tag

end RustM4.SourceAdmission
