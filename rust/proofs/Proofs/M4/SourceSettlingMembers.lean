import Proofs.M4.SourceScheduledResolutionBare

/-! A clause family declares no members. The declaration pass of the lowering
adds every member to a scope of the document, and the families that it reserves
stand after all of these. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {b : Nat} {g h : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {t : Slice U16} {r : lower.Region} {owner : graph.Instance} {src : graph.Property}

private structure Bare (b : Nat) (g : graph.Graph) : Prop where
  bodies : b ≤ g.bodies.val.length
  rows : ∀ (i : graph.Instance) a, b ≤ i.val → g.bodies.val[i.val]? = some a →
    a.kind = .Family → a.properties.val = []

private theorem Bare.same (ok : Bare b g) (bodies : h.bodies = g.bodies) : Bare b h :=
  ⟨by rw [bodies]; exact ok.bodies,by rw [bodies]; exact ok.rows⟩

private theorem Bare.edit (ok : Bare b g) {back}
    (call : graph.Graph.edit g i = .ok (a,back)) (c : graph.Algorithm)
    (keep : b ≤ i.val → c.kind = .Family → a.kind = .Family ∧ c.properties = a.properties) :
    Bare b (back c) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨by rw [put_length]; exact ok.bodies,?_⟩
  intro j x low hit kind
  by_cases same : j = i
  · subst j
    cases Option.some.inj (hit.symm.trans (put_self read c))
    obtain ⟨was,eq⟩ := keep low kind
    rw [eq]
    exact ok.rows _ _ low read was
  rw [put_other _ same] at hit
  exact ok.rows _ _ low hit kind

private theorem Bare.slot (ok : Bare b g) {kind}
    (call : graph.Graph.slot g kind = .ok (i,h)) :
    Bare b h ∧ ∀ c, h.bodies.val[i.val]? = some c → c.kind = kind := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add : v.val = g.bodies.val ++ [unused g.next_identity kind] := Host.pushedAny push
  refine ⟨⟨?_,?_⟩,?_⟩
  · change _ ≤ v.val.length
    rw [add,List.length_append]
    exact ok.bodies.trans (Nat.le_add_right _ _)
  · intro j x low hit
    change v.val[j.val]? = some x at hit
    rw [add] at hit
    by_cases old : j.val < g.bodies.val.length
    · rw [List.getElem?_append_left old] at hit
      exact ok.rows _ _ low hit
    rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at hit
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hit)
    exact fun _ => rfl
  intro c hit
  change v.val[g.bodies.val.length]? = some c at hit
  rw [add] at hit
  simp only [List.getElem?_concat_length,Option.some.injEq] at hit
  subst hit
  rfl

private theorem Bare.declare (ok : Bare b g) {p m} (low : p.owner.val < b)
    (call : graph.Graph.declare g p = .ok (m,h)) : Bare b h := by
  unfold graph.Graph.declare at call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
  obtain ⟨w,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact (ok.same (h := {g with members := v}) rfl).edit edit {c with properties := w}
    fun high => absurd low (Nat.not_lt.mpr high)

private theorem Bare.expression (ok : Bare b g) {v : graph.Term} {loc m}
    (call : graph.Graph.expression g v loc = .ok (m,h)) : Bare b h ∧ h.bodies = g.bodies := by
  unfold graph.Graph.expression at call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨ok.same rfl,rfl⟩

private theorem Bare.single (ok : Bare b g) {m id}
    (call : graph.Graph.single g m = .ok (id,h)) : Bare b h ∧ h.bodies = g.bodies := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨ok.same rfl,rfl⟩

private theorem Bare.signature (ok : Bare b g) {v m}
    (call : graph.Graph.signature g v = .ok (m,h)) : Bare b h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same rfl

private theorem Bare.named (ok : Bare b g) (names : graph.Names) : Bare b {g with names} :=
  ok.same rfl

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r t g ps = .ok (h,out)) (ok : Bare b g) :
    Bare b h := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ok
  | cons p tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih more call (ok.named names)

private theorem Bare.unpack (ok : Bare b g) {sigId ps}
    (call : lower.Region.unpack r ps t g = .ok (sigId,h)) : Bare b h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((captures (rest_start _) read ok).signature first).signature call

private theorem projections {it : Cursor raw.Pattern} {xs sigId} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max) (low : owner.val < b)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Bare b g) : Bare b h := by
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
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,singleton,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    obtain ⟨one,kind⟩ := (ok.named names).slot helper
    obtain ⟨two,same2⟩ := one.expression value
    obtain ⟨three,same3⟩ := two.single bundle
    have plain : binding.kind = .Written := kind _ (by
      have read := (SourceImage.PropertyOwners.slotOf editHelper).1
      rwa [same3,same2] at read)
    have four := three.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
      fun _ family => by cases plain.symm.trans family
    obtain ⟨five,kind⟩ := four.slot projection
    obtain ⟨six,same6⟩ := five.expression callee
    obtain ⟨seven,same7⟩ := six.expression arg
    obtain ⟨eight,same8⟩ := seven.single args
    obtain ⟨nine,same9⟩ := eight.expression invoke
    obtain ⟨ten,same10⟩ := nine.single singleton
    have plain : wrapper.kind = .Inferred := kind _ (by
      have read := (SourceImage.PropertyOwners.slotOf editWrapper).1
      rwa [same10,same9,same8,same7,same6] at read)
    have projected := ten.edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
      fun _ family => by cases plain.symm.trans family
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (projected.declare low stored)

private theorem Bare.assignment (ok : Bare b g) {v} (low : owner.val < b)
    (call : lower.Region.assignment r owner src v t g = .ok h) : Bare b h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) low call (ok.unpack first)

private theorem branches {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g owner = .ok h) (ok : Bare b g) : Bare b h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons head tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := ok.edit own {branch with kind := .Branch} fun _ kind => by cases kind
    exact ih more call (first.edit group {family with arms} fun _ kind => ⟨kind,rfl⟩)

private theorem family {cs} (low : owner.val < b)
    (call : lower.Region.family r owner cs t g = .ok h) (ok : Bare b g) : Bare b h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨arms,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have updated := ok.edit edit {c with kind := .Written, parameters, arms}
        fun _ kind => by cases kind
      exact (updated.named names).declare low stored
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,added,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    exact ((branches (rest_start _) added (ok.slot slot).1).named names).declare low stored

private theorem members {tree} {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (low : owner.val < b)
    (call : lower.Region.members_loop it r owner t tree g = .ok h) (ok : Bare b g) :
    Bare b h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons decl ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases decl with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih more call ((ok.named names).declare low stored)
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have held := (ok.named names).edit edit {c with assignment := some (.Holder row)}
        fun _ kind => ⟨kind,rfl⟩
      exact ih more call ((held.declare low stored).assignment low added)
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        exact ih more call (family low added ok)

private theorem owners {tree : raw.Tree} {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ tree.bodies.val.length)
    (ids : r.bodies.val + tree.bodies.val.length ≤ b)
    (call : declareAt r t tree it g = .ok h) (ok : Bare b g) : Bare b h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest (bound.trans tree.bodies.property)
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨owner,body,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    have low : owner.val < b := by
      have cap := ok.bodies.trans g.bodies.property
      obtain ⟨_,again,edge⟩ := body_at r it.count (by unfold Room; omega)
      cases Result.ok_injective (again.symm.trans body)
      change owner.val = r.bodies.val + it.count.val at edge
      omega
    exact ih (it := j) tail (by omega) call (members (rest_start _) low step ok)

/-- A clause family that a document adds declares no members. -/
theorem family_members {unit : graph.Unit} {d : raw.Document}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (i : graph.Instance) a, g.bodies.val.length ≤ i.val → h.bodies.val[i.val]? = some a →
      a.kind = .Family → a.properties.val = [] := by
  have kinds := SourceAdmission.source_scope_kind index fit call
  obtain ⟨a,prior,_,_,_,_,count,_,_,_,_,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have bare : Bare (g.bodies.val.length + d.tree.bodies.val.length) h := by
    refine owners rest (by simp [enumerated]) (by simp [baseOf]) pass ⟨count.ge,?_⟩
    intro i b low hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    rw [count] at this
    omega
  intro i b low hit kind
  by_cases extra : g.bodies.val.length + d.tree.bodies.val.length ≤ i.val
  · exact bare.rows i b extra hit kind
  have inside : i.val - g.bodies.val.length < d.tree.bodies.val.length := by omega
  have cap := inside.trans_le d.tree.bodies.property
  obtain ⟨w,eq⟩ : ∃ w : Usize, w.val = i.val - g.bodies.val.length :=
    ⟨Usize.ofNatCore _ (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
  obtain ⟨c,at_,other⟩ := kinds w _ (List.getElem?_eq_getElem (by rw [eq]; exact inside)) i (by
    change i.val = g.bodies.val.length + w.val
    omega)
  cases Option.some.inj (at_.symm.trans hit)
  exact (other kind).elim

end RustM4.Configured.SourceSettling
