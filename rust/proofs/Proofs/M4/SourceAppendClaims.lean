import Proofs.M4.BillSource

/-! A loaded document starts after the bodies already in the graph, so
every raw destination moves by the body offset of its region. The region
adds with saturation. Follow the declaration pass with the address that
the region returns, then use the bound that the parser gives for each
destination to recover the exact sum. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom Configured.Absent

namespace SourceAppendClaims

variable {g h : graph.Graph} {r : lower.Region} {text : Slice U16}
  {owner : graph.Instance} {tree : raw.Tree}

/-- The address that the region returns for a raw body. Success alone does
not rule out saturation, since a declaration never reads its destination. -/
private def place (r : lower.Region) (i : Nat) : Nat := min Usize.max (r.bodies.val + i)

private theorem placed {b j} (call : lower.Region.body r b = .ok j) :
    j.val = place r b.val := by
  simp only [lower.Region.body,lift,bind_ok,Result.ok.injEq] at call
  subst j
  exact Structural.saturated _ _

private theorem placedArm {c x} (call : lower.Region.arm r c = .ok x) :
    x.body.val = place r c.body.val := by
  rw [lower.Region.arm] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,entry,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact placed entry

private theorem cost_cons (x : Nat) (xs : List Nat) (k : Nat) :
    Bill.cost (x :: xs) k = Bill.use x k + Bill.cost xs k := by
  simp only [Bill.use,Bill.cost,List.count_cons,List.count_nil]
  omega

private theorem use_le {x : Nat} {xs : List Nat} (mem : x ∈ xs) (k : Nat) :
    Bill.use x k ≤ Bill.cost xs k :=
  Int.ofNat_le.mpr ((List.singleton_sublist.mpr mem).count_le k)

/-- A property or a holder spends its own destination once, as a member. -/
private theorem direct {b : raw.Body} {id : graph.Instance}
    (entry : lower.Region.body r b = .ok id)
    (step : Bill.Step g h (Bill.use id.val) Bill.free Bill.free) :
    Bill.Claims g h [place r b.val] := by
  refine step.adjust fun k => ?_
  rw [placed entry]
  simp [Bill.free,Bill.use,Bill.cost]

/-- The arms of a conditional group spend only branch charges. -/
private theorem branches {i} {it : Iter raw.Clause} {cs : List raw.Clause} (rest : Rest it cs)
    (call : lower.Region.family_loop it r g i = .ok h) :
    Bill.Step g h Bill.free (Bill.cost (cs.map fun c => place r c.body.val)) Bill.free := by
  induction cs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact (Bill.Step.refl _).adjust fun _ => by simp [Bill.cost,Bill.free]
  | cons c cs ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨x,entry,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,shell,call⟩ := returned call
    obtain ⟨arms,push,call⟩ := returned call
    have tagged := Bill.Step.keep own {branch with kind := .Branch} rfl rfl rfl
    have added := Bill.Step.arm shell {family with arms} (Host.pushedAny push) rfl rfl
    refine ((tagged.before added).trans (ih more call)).adjust fun k => ?_
    rw [placedArm entry]
    simp only [List.map_cons,cost_cons,Bill.free]
    omega

/-- One ordinary clause spends its body twice, as an arm and as a member.
A conditional group pays for its member with the fresh shell. -/
private theorem group {cs} (call : lower.Region.family r owner cs text g = .ok h) :
    Bill.Claims g h ((Registry.arms cs).map (place r)) := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have atHead : cs.branches.val[0]? = some head := by simpa [fetch] using read
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨id,entry,call⟩ := returned call
      obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
      obtain ⟨params,_,call⟩ := returned call
      obtain ⟨x,arm,call⟩ := returned call
      obtain ⟨arms,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have added := Bill.Step.arm edit {old with kind := .Written, parameters := params, arms}
        (Host.pushedAny push) rfl rfl
      have spent : place r head.body.val ∈ (Registry.arms cs).map (place r) :=
        List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? atHead))
      refine ((added.after (.names _ names)).trans (Bill.Step.declared stored)).adjust fun k => ?_
      rw [placedArm arm]
      change Bill.free k + Bill.use id.val k ≤ _ ∧ _
      rw [placed entry]
      have := use_le spent k
      simp only [Bill.free]
      omega
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have arms := branches (rest_start _) rows
    rw [deref_val] at arms
    have shell := ((Bill.Step.slot fresh).trans arms).after (.names _ names)
    refine (shell.trans (Bill.Step.declared stored)).adjust fun k => ?_
    simp only [Bill.free,Bill.earn,Bill.use,Bill.cost,Registry.arms,List.map_map,
      Function.comp_def]
    omega

private theorem declarations {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) :
    Bill.Claims g h ((ds.flatMap (Bundles.destinations tree)).map (place r)) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact (Bill.Step.refl _).adjust fun _ => by simp [Bill.free,Bill.cost]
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
      exact Bill.Step.chain (direct entry step) (ih more call)
    | Assignment serial row targets b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,entry,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,unpacked,call⟩ := returned call
      have holder := (Bill.Step.names g names).before
        (Bill.Step.keep edit {a with assignment := some (.Holder row)} rfl rfl rfl)
      have step := (holder.before (Bill.Step.declared stored)).after
        (Bill.Step.assignment unpacked)
      exact Bill.Step.chain (direct entry step) (ih more call)
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        refine Bill.Step.chain ?_ (ih more call)
        simpa [Bundles.destinations,Registry.posted,Registry.bodies,selected,Blocks.prop,
          Shells.cell] using group start

private theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) :
    Bill.Claims g h ((ss.flatMap (Bundles.addresses tree)).map (place r)) := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact (Bill.Step.refl _).adjust fun _ => by simp [Bill.free,Bill.cost]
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
    exact Bill.Step.chain first (ih tail (by omega) call)

end SourceAppendClaims

/-- The declaration pass of a loaded module charges member references and
branch bodies only for its own raw destinations, each at its exact shifted
address. Rows and the empty sentinel are never charged. -/
theorem source_append_claims {g h : graph.Graph} {r : lower.Region} {t : Slice U16}
    {d : raw.Document} {cap : Usize} {profile : reader.Profile}
    (read : parser.parse t cap profile = .ok d)
    (room : r.bodies.val + d.tree.bodies.val.length ≤ Usize.max)
    (call : declareAt r t d.tree (enumerated d.tree.bodies) g = .ok h) :
    Bill.Claims g h
      ((d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map (r.bodies.val + ·)) := by
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have step := SourceAppendClaims.owners rest (by simp [enumerated]) call
  have exactly : ∀ i ∈ d.tree.bodies.val.flatMap (Bundles.addresses d.tree),
      SourceAppendClaims.place r i = r.bodies.val + i := by
    intro i mem
    have once := (List.count_pos_iff.mpr mem).trans_le (Bundles.consumed read i)
    have low : i < d.tree.bodies.val.length := by
      by_contra out
      simp [out] at once
    exact Nat.min_eq_right (by omega)
  rwa [List.map_congr_left exactly] at step

end RustM4.SourceAdmission
