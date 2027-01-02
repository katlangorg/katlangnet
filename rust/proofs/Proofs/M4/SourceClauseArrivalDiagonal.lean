import Proofs.M4.SourceClauseArrivalCharges

/-! A budget shared between members and arms. The one double use of
the same written address is a self arm. Once present it stays present
through the remainder of the declaration pass. -/

namespace RustM4.Configured.SourceClauseArrival.Diagonal

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom Absent SourceAdmission
open Ownership.RowStorage

variable {g h v : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner i : graph.Instance} {tree : raw.Tree} {xs ys : List Nat}

def Self (g : graph.Graph) (i : graph.Instance) :=
  ∃ x, g.bodies.val[i.val]? = some x ∧ i.val ∈ branches x

private def Forward (g h : graph.Graph) := ∀ i, Self g i → Self h i

private theorem Forward.trans (one : Forward g h) (two : Forward h v) : Forward g v :=
  fun i hit => two i (one i hit)

private theorem edit {a back} (call : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) (arms : a.arms.val ⊆ b.arms.val) : Forward g (back b) := by
  obtain ⟨get,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  rintro j ⟨x,hit,mem⟩
  by_cases same : j = i
  · subst j
    cases Option.some.inj (hit.symm.trans get)
    exact ⟨b,put_self get b,List.map_subset _ arms mem⟩
  exact ⟨x,(put_other g same b).trans hit,mem⟩

private theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Forward g h := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,atId,call⟩ := returned call
  obtain ⟨props,_,call⟩ := returned call
  cases Result.ok_injective call
  exact edit atId {a with properties := props} (List.Subset.refl _)

private theorem slot {k} (call : graph.Graph.slot g k = .ok (i,h)) : Forward g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨bs,push,call⟩ := returned call
  cases Result.ok_injective call
  rintro j ⟨a,hit,mem⟩
  refine ⟨a,?_,mem⟩
  change bs.val[j.val]? = _
  rwa [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

private theorem assignment {p ps} (call : lower.Region.assignment r owner p ps text g = .ok h) :
    Forward g h := by
  rintro j ⟨x,hit,mem⟩
  obtain ⟨y,get,_,same⟩ := (source_assignment_branches call).1 _ _ hit
  exact ⟨y,get,by simpa only [branches,same] using mem⟩

private theorem arm {a back} {x : graph.Arm} {bs : alloc.vec.Vec graph.Arm}
    (call : graph.Graph.edit g i = .ok (a,back))
    (push : alloc.vec.Vec.push a.arms x = .ok bs) (b : graph.Algorithm) (same : b.arms = bs) :
    Forward g (back b) ∧ (i.val = x.body.val → Self (back b) i) := by
  refine ⟨edit call b (by rw [same,Host.pushedAny push]; exact List.subset_append_left ..),?_⟩
  obtain ⟨hit,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact fun eq => ⟨b,put_self hit b,by simp [branches,same,Host.pushedAny push,eq]⟩

private theorem family_rows {it : Iter raw.Clause} {cs} (rest : Rest it cs)
    (call : lower.Region.family_loop it r g i = .ok h) : Forward g h := by
  induction cs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact fun _ => id
  | cons c cs ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,shell,call⟩ := returned call
    obtain ⟨arms,push,call⟩ := returned call
    exact (edit own {branch with kind := .Branch} (List.Subset.refl _)).trans
      ((arm shell push {family with arms} rfl).1.trans (ih more call))

def Shared (g h : graph.Graph) (xs : List Nat) : Prop :=
  ∀ i, ¬Self h i → ¬Self g i ∧ Bill.members g i.val + Bill.arms g i.val ≤
    Bill.members h i.val + Bill.arms h i.val + Bill.cost xs i.val

private theorem Shared.chain (a : Shared g h xs) (b : Shared h v ys) : Shared g v (xs ++ ys) := by
  intro i no
  obtain ⟨earlier,next⟩ := b i no
  obtain ⟨old,one⟩ := a i earlier
  refine ⟨old,?_⟩
  simp only [Bill.cost,List.count_append] at *
  omega

private theorem Shared.empty (g) : Shared g g [] := by
  intro i no
  exact ⟨no,by simp [Bill.cost]⟩

private theorem direct {b : raw.Body} {idx : graph.Instance}
    (entry : lower.Region.body r b = .ok idx)
    (step : Bill.Step g h (Bill.use idx.val) Bill.free Bill.free) (prior : Forward g h) :
    Shared g h [(prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.place) r b.val] := by
  intro i no
  rw [←(prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.placed) entry]
  refine ⟨fun hit => no (prior i hit),?_⟩
  have one := step.targets i.val
  have two := step.branches i.val
  simp only [Bill.use,Bill.free] at one two
  omega

/-- One ordinary clause spends its body twice, as an arm and as a member.
A conditional group pays for its member with the fresh shell. -/
private theorem group {cs} (call : lower.Region.family r owner cs text g = .ok h) :
    Shared g h ((Registry.arms cs).map ((prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.place) r)) := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨id,entry,call⟩ := returned call
      obtain ⟨⟨old,_⟩,written,call⟩ := returned call
      obtain ⟨params,_,call⟩ := returned call
      obtain ⟨x,atArm,call⟩ := returned call
      obtain ⟨arms,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have added := Bill.Step.arm written {old with kind := .Written, parameters := params, arms}
        (Host.pushedAny push) rfl rfl
      have moved := arm written push {old with kind := .Written, parameters := params, arms} rfl
      have passes := declared stored
      have paid := (added.after (.names _ names)).trans (Bill.Step.declared stored)
      intro i no
      have avoid : ¬Self _ i := fun hit => no (passes i hit)
      have same : id.val = x.body.val := ((prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.placed)
        entry).trans ((prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.placedArm) atArm).symm
      have different : id.val ≠ i.val := by
        intro eq
        cases UScalar.eq_of_val_eq eq
        exact avoid (moved.2 same)
      refine ⟨fun hit => avoid (moved.1 _ hit),?_⟩
      have one := paid.targets i.val
      have two := paid.branches i.val
      change _ ≤ _ + (Bill.free _ + Bill.use id.val i.val) at one
      rw [←same] at two
      simp only [Bill.free,Bill.use,Bill.cost,List.count_singleton,beq_eq_false_iff_ne.mpr different,
        Bool.false_eq_true,ite_false] at one two
      unfold Bill.cost
      omega
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have arms := (prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.branches) (rest_start _) rows
    rw [deref_val] at arms
    have shell := ((Bill.Step.slot fresh).trans arms).after (.names _ names)
    have paid := shell.trans (Bill.Step.declared stored)
    have keep := (slot fresh).trans (family_rows (rest_start _) rows)
    intro i no
    refine ⟨fun hit => no (declared stored i (keep i hit)),?_⟩
    have one := paid.targets i.val
    have two := paid.branches i.val
    simp only [Bill.free,Bill.earn,Bill.use,Bill.cost,Registry.arms,List.map_map,
      Function.comp_def] at one two ⊢
    omega

private theorem declarations {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) :
    Shared g h ((ds.flatMap (Bundles.destinations tree)).map ((prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.place) r)) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact Shared.empty _
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    rw [List.flatMap_cons,List.map_append]
    cases d with
    | Property word b pub marker =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,entry,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      have step := (Bill.Step.names g names).before (Bill.Step.declared stored)
      exact Shared.chain (direct entry step (fun i hit => declared stored i hit)) (ih more call)
    | Assignment serial row targets b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,entry,call⟩ := returned call
      obtain ⟨⟨a,_⟩,atId,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,unpacked,call⟩ := returned call
      have holder := (Bill.Step.names g names).before
        (Bill.Step.keep atId {a with assignment := some (.Holder row)} rfl rfl rfl)
      have step := (holder.before (Bill.Step.declared stored)).after
        (Bill.Step.assignment unpacked)
      exact Shared.chain (direct entry step ((edit atId {a with assignment := some (.Holder row)} (List.Subset.refl _)).trans
        ((declared stored).trans (assignment unpacked)))) (ih more call)
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        refine Shared.chain ?_ (ih more call)
        simpa [Bundles.destinations,Registry.posted,Registry.bodies,selected,Blocks.prop,
          Shells.cell] using group start

private theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) :
    Shared g h ((ss.flatMap (Bundles.addresses tree)).map ((prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.place) r)) := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact Shared.empty _
  | cons s ss ih =>
    obtain ⟨j,read,tail,_⟩ := RustM4.advance rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,members,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at members
    have first := declarations (rest_start _) members
    rw [deref_val] at first
    rw [List.length_cons] at bound
    rw [List.flatMap_cons,List.map_append]
    exact Shared.chain first (ih tail (by omega) call)

theorem combined {g h : graph.Graph} {r : lower.Region} {t : Slice U16}
    {d : raw.Document} {cap : Usize} {profile : reader.Profile}
    (read : parser.parse t cap profile = .ok d)
    (room : r.bodies.val + d.tree.bodies.val.length ≤ Usize.max)
    (call : declareAt r t d.tree (enumerated d.tree.bodies) g = .ok h) :
    Shared g h
      ((d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map (r.bodies.val + ·)) := by
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have step := owners rest (by simp [enumerated]) call
  have exactly : ∀ i ∈ d.tree.bodies.val.flatMap (Bundles.addresses d.tree),
      (prior% SourceAppendClaims SourceAdmission.SourceAppendClaims.place) r i = r.bodies.val + i := by
    intro i mem
    have once := (List.count_pos_iff.mpr mem).trans_le (Bundles.consumed read i)
    have low : i < d.tree.bodies.val.length := by
      by_contra out
      simp [out] at once
    exact Nat.min_eq_right (by omega)
  rwa [List.map_congr_left exactly] at step

end RustM4.Configured.SourceClauseArrival.Diagonal
