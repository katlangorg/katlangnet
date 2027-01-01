import Proofs.M4.SourceEnteringLoaded
import Proofs.M4.SourceSettlingMembers
import Proofs.M4.SourcePreludePlacement
import Proofs.M4.SourceAppendWiring

/-! A function with a written head stores one clause, and its body is the
function itself. Only a family of clauses refers to other bodies. So the body of
a clause is never met again below it, except through itself. The same walk over the
lowered document shows that its bodies and members name stored handles, whatever the
earlier bodies hold: an accepted program can have aliases. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel RustM2 Lowering
open SourceAdmission.SourceBranches SourceImage
open Absent (Wiring.Body Wiring.Direct Wiring.Clause)

/-- A body that is no family has no clause but itself. -/
def OwnArms (g : graph.Graph) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a → a.kind ≠ .Family →
    ∀ x ∈ a.arms.val, x.body = i

variable {base b p q : Nat} {o g h : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {t : Slice U16} {r : lower.Region} {owner : graph.Instance} {src : graph.Property}

/-- Below `base` the bodies of the old graph stand, up to `b` those of the document. The
pattern lists of the document end at `p`. -/
private structure Kept (base b p : Nat) (o g : graph.Graph) : Prop where
  size : b ≤ g.bodies.val.length
  heads : p ≤ g.patterns.val.length
  blank : 0 < g.patterns.val.length
  links : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length
  wired : ∀ (i : Nat) a, base ≤ i → g.bodies.val[i]? = some a →
    Wiring.Body g.bodies.val.length g.patterns.val.length a
  old : ∀ i, i < base → g.bodies.val[i]? = o.bodies.val[i]?
  low : ∀ (i : graph.Instance) a, base ≤ i.val → i.val < b → g.bodies.val[i.val]? = some a →
    ∀ x ∈ a.arms.val, x.body = i
  high : ∀ (i : graph.Instance) a, b ≤ i.val → g.bodies.val[i.val]? = some a → a.kind ≠ .Family →
    ∀ x ∈ a.arms.val, x.body = i
  alone : ∀ (i : Nat) a, base ≤ i → g.bodies.val[i]? = some a → a.module = none

private theorem Kept.same (ok : Kept base b p o g) (bodies : h.bodies = g.bodies)
    (members : h.members = g.members)
    (lists : g.patterns.val.length ≤ h.patterns.val.length) : Kept base b p o h := by
  obtain ⟨size,heads,blank,links,wired,old,low,high,alone⟩ := ok
  rw [← bodies] at size links wired old low high alone
  rw [← members] at links
  exact ⟨size,heads.trans lists,blank.trans_le lists,links,
    fun i a one hit => (wired i a one hit).later le_rfl lists,old,low,high,alone⟩

private theorem Kept.raise (ok : Kept base b p o g) (le : q ≤ g.patterns.val.length) :
    Kept base b q o g :=
  ⟨ok.size,le,ok.blank,ok.links,ok.wired,ok.old,ok.low,ok.high,ok.alone⟩

private theorem Kept.edit (ok : Kept base b p o g) {back}
    (call : graph.Graph.edit g i = .ok (a,back)) (c : graph.Algorithm) (above : base ≤ i.val)
    (good : Wiring.Body g.bodies.val.length g.patterns.val.length a →
      Wiring.Body g.bodies.val.length g.patterns.val.length c)
    (low : i.val < b → (∀ x ∈ a.arms.val, x.body = i) → ∀ x ∈ c.arms.val, x.body = i)
    (high : b ≤ i.val → c.kind ≠ .Family → a.kind ≠ .Family ∧ c.arms = a.arms)
    (own : c.module = a.module := by rfl) : Kept base b p o (back c) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨by rw [put_length]; exact ok.size,ok.heads,ok.blank,
    fun m mem => by rw [put_length]; exact ok.links m mem,fun j x one hit => ?_,
    fun j less => ?_,fun j x one two hit => ?_,fun j x one hit kind => ?_,fun j x one hit => ?_⟩
  · rw [put_length]
    change Wiring.Body _ g.patterns.val.length x
    simp only [put,RustM3.write_val] at hit
    by_cases same : i.val = j
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
      cases Option.some.inj hit
      exact good (ok.wired _ _ one read)
    rw [List.getElem?_set_ne same] at hit
    exact ok.wired _ _ one hit
  · rw [← ok.old j less]
    simp only [put,RustM3.write_val]
    exact List.getElem?_set_ne (by omega)
  · by_cases same : j = i
    · subst j
      cases Option.some.inj (hit.symm.trans (put_self read c))
      exact low two (ok.low _ _ one two read)
    rw [put_other _ same] at hit
    exact ok.low _ _ one two hit
  · by_cases same : j = i
    · subst j
      cases Option.some.inj (hit.symm.trans (put_self read c))
      obtain ⟨was,eq⟩ := high one kind
      rw [eq]
      exact ok.high _ _ one read was
    rw [put_other _ same] at hit
    exact ok.high _ _ one hit kind
  simp only [put,RustM3.write_val] at hit
  by_cases same : i.val = j
  · subst same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    exact own.trans (ok.alone _ _ one read)
  rw [List.getElem?_set_ne same] at hit
  exact ok.alone _ _ one hit

/-- An edit that leaves the kind and the clauses alone. -/
private theorem Kept.plain (ok : Kept base b p o g) {back}
    (call : graph.Graph.edit g i = .ok (a,back)) (c : graph.Algorithm) (above : base ≤ i.val)
    (good : Wiring.Body g.bodies.val.length g.patterns.val.length a →
      Wiring.Body g.bodies.val.length g.patterns.val.length c)
    (kind : c.kind = a.kind) (arms : c.arms = a.arms) (own : c.module = a.module := by rfl) :
    Kept base b p o (back c) :=
  ok.edit call c above good (fun _ own => by rwa [arms]) (fun _ other => ⟨by rwa [← kind],arms⟩)
    own

private theorem Kept.slot (ok : Kept base b p o g) (le : base ≤ b) {kind}
    (call : graph.Graph.slot g kind = .ok (i,h)) (head : Wiring.Direct kind) :
    Kept base b p o h ∧ b ≤ i.val ∧ i.val < h.bodies.val.length ∧
      ∀ c, h.bodies.val[i.val]? = some c → c.kind = kind := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add : v.val = g.bodies.val ++ [unused g.next_identity kind] := Host.pushedAny push
  have size := ok.size
  have now : ∀ (j : Nat) x, v.val[j]? = some x → g.bodies.val[j]? = some x ∨
      j = g.bodies.val.length ∧ x = unused g.next_identity kind := by
    intro j x hit
    rw [add] at hit
    by_cases old : j < g.bodies.val.length
    · rw [List.getElem?_append_left old] at hit
      exact .inl hit
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_append,List.length_singleton] at low
    have eq : j = g.bodies.val.length := by omega
    subst eq
    simp only [List.getElem?_concat_length,Option.some.injEq] at hit
    exact .inr ⟨rfl,hit.symm⟩
  have more : g.bodies.val.length < v.val.length := by
    rw [add,List.length_append,List.length_singleton]
    omega
  refine ⟨⟨size.trans more.le,ok.heads,ok.blank,fun m mem => (ok.links m mem).trans more,
    fun j x one hit => ?_,fun j less => ?_,fun j x one two hit => ?_,
    fun j x one hit other => ?_,fun j x one hit => ?_⟩,size,more,fun c hit => ?_⟩
  · rcases now _ _ hit with old | ⟨_,rfl⟩
    · exact (ok.wired _ _ one old).later more.le le_rfl
    exact ⟨rfl,head,ok.blank,nofun⟩
  · rw [← ok.old j less]
    change v.val[j]? = _
    rw [add,List.getElem?_append_left (by omega)]
  · rcases now _ _ hit with old | ⟨_,rfl⟩
    · exact ok.low _ _ one two old
    exact nofun
  · rcases now _ _ hit with old | ⟨_,rfl⟩
    · exact ok.high _ _ one old other
    exact nofun
  · rcases now _ _ hit with old | ⟨_,rfl⟩
    · exact ok.alone _ _ one old
    rfl
  rcases now _ _ hit with old | ⟨_,rfl⟩
  · exact absurd (List.getElem?_eq_some_iff.mp old).choose (Nat.lt_irrefl _)
  rfl

private theorem Kept.declare (ok : Kept base b p o g) {x m} (above : base ≤ x.owner.val)
    (inside : x.body.val < g.bodies.val.length)
    (call : graph.Graph.declare g x = .ok (m,h)) : Kept base b p o h := by
  unfold graph.Graph.declare at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
  obtain ⟨w,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have first : Kept base b p o {g with members := v} := by
    refine ⟨ok.size,ok.heads,ok.blank,fun y mem => ?_,ok.wired,ok.old,ok.low,ok.high,ok.alone⟩
    change y ∈ v.val at mem
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.links y old
    exact inside
  exact first.plain edit {c with properties := w} above
    (fun w => ⟨w.parent,w.head,w.signature,w.arms⟩) rfl rfl

private theorem Kept.expression (ok : Kept base b p o g) {v : graph.Term} {loc m}
    (call : graph.Graph.expression g v loc = .ok (m,h)) : Kept base b p o h := by
  unfold graph.Graph.expression at call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same rfl rfl le_rfl

private theorem Kept.single (ok : Kept base b p o g) {m id}
    (call : graph.Graph.single g m = .ok (id,h)) : Kept base b p o h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same rfl rfl le_rfl

private theorem Kept.signature (ok : Kept base b p o g) {v m}
    (call : graph.Graph.signature g v = .ok (m,h)) :
    Kept base b p o h ∧ m.val < h.patterns.val.length := by
  obtain ⟨step,inside⟩ := Absent.Wiring.signature call
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨ok.same rfl rfl step.lists,inside⟩

private theorem Kept.named (ok : Kept base b p o g) (names : graph.Names) :
    Kept base b p o {g with names} := ok.same rfl rfl le_rfl

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r t g ps = .ok (h,out)) (ok : Kept base b p o g) :
    Kept base b p o h := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ok
  | cons target tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases target <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih more call (ok.named names)

private theorem Kept.unpack (ok : Kept base b p o g) {sigId ps}
    (call : lower.Region.unpack r ps t g = .ok (sigId,h)) :
    Kept base b p o h ∧ sigId.val < h.patterns.val.length := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((captures (rest_start _) read ok).signature first).1.signature call

private theorem projections (le : base ≤ b) {it : Cursor raw.Pattern} {xs sigId}
    (rest : Rest it.iter xs) (bound : it.count.val + xs.length ≤ Usize.max)
    (above : base ≤ owner.val) (sig : sigId.val < p)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Kept base b p o g) : Kept base b p o h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons target tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases target <;> try solve | simp at call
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
    obtain ⟨one,late,_,_⟩ := (ok.named names).slot le helper (by intro _ _ _; exact nofun)
    have three := (one.expression value).single bundle
    have four := three.plain editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
      (le.trans late) (fun w => ⟨w.parent,w.head,sig.trans_le three.heads,w.arms⟩) rfl rfl
    obtain ⟨five,late,_,_⟩ := four.slot le projection (by intro _ _ _; exact nofun)
    have ten := (((five.expression callee).expression arg).single args |>.expression
      invoke).single singleton
    have projected := ten.plain editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
      (le.trans late) (fun w => ⟨w.parent,w.head,w.signature,w.arms⟩) rfl rfl
    have inside := (SourceImage.PropertyOwners.slotOf editWrapper)
    rw [List.length_cons] at bound
    refine ih (it := j) more (by omega) call (projected.declare above ?_ stored)
    rw [inside.2,put_length]
    exact (List.getElem?_eq_some_iff.mp inside.1).choose

private theorem Kept.assignment (ok : Kept base b p o g) (le : base ≤ b) {v}
    (above : base ≤ owner.val)
    (call : lower.Region.assignment r owner src v t g = .ok h) : Kept base b p o h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨before,sig⟩ := ok.unpack first
  have after := projections le (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) above sig call (before.raise le_rfl)
  exact after.raise (before.heads.trans after.heads)

/-- The clause of a head refers to the body and to the parameters of the head. -/
private theorem arm_body {c : raw.Clause} {x : graph.Arm} (call : lower.Region.arm r c = .ok x) :
    lower.Region.signature r c.parameters = .ok x.patterns ∧
      lower.Region.body r c.body = .ok x.body := by
  unfold lower.Region.arm at call
  obtain ⟨_,head,call⟩ := returned call
  obtain ⟨_,body,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨head,body⟩

/-- The bodies of a document stand between the old bodies and the reserved ones. -/
private theorem placed {n : Nat} (start : r.bodies.val = base) (room : base + n ≤ Usize.max)
    {c : raw.Body} (low : c.val < n) (call : lower.Region.body r c = .ok i) :
    i.val = base + c.val := by
  obtain ⟨_,again,edge⟩ := body_at r c (by unfold Room; omega)
  cases Result.ok_injective (again.symm.trans call)
  change i.val = r.bodies.val + c.val at edge
  omega

private theorem branches {n : Nat} (start : r.bodies.val = base) (room : base + n ≤ Usize.max)
    {family : graph.Instance} {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (inside : ∀ c ∈ xs, c.body.val < n ∧ r.patterns.val + c.parameters.val < p)
    (late : base + n ≤ family.val) (low : family.val < g.bodies.val.length)
    (call : lower.Region.family_loop it r g family = .ok h) (ok : Kept base (base+n) p o g)
    (kind : ∀ c, g.bodies.val[family.val]? = some c → c.kind = .Family) :
    Kept base (base+n) p o h ∧ family.val < h.bodies.val.length := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨ok,low⟩
  | cons head tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,arm,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨group,_⟩,edit,call⟩ := returned call
    obtain ⟨arms,push,call⟩ := returned call
    obtain ⟨below,list⟩ := inside head List.mem_cons_self
    have eq := placed start room below (arm_body arm).2
    have first := ok.edit own {branch with kind := .Branch} (by omega)
      (fun w => ⟨w.parent,by intro _ _ _; exact nofun,w.signature,w.arms⟩) (fun _ own => own)
      fun high => absurd high (by omega)
    have stored := Absent.Wiring.arm (r := r) (c := head)
      ⟨lt_of_lt_of_le (by omega) first.size,list.trans_le first.heads⟩ arm
    obtain ⟨_,backOwn⟩ := SourceImage.PropertyOwners.slotOf own
    obtain ⟨readGroup,backGroup⟩ := SourceImage.PropertyOwners.slotOf edit
    have same : group.kind = .Family := by
      rw [backOwn,put_other _ (fun eq' => by rw [eq'] at late; omega)] at readGroup
      exact kind _ readGroup
    have still := (List.getElem?_eq_some_iff.mp readGroup).choose
    refine ih more (fun c hit => inside c (List.mem_cons_of_mem _ hit))
      (by rw [backGroup,put_length]; exact still) call
      (first.edit edit {group with arms} (by omega) (fun w => ⟨w.parent,w.head,w.signature,by
          intro x hit
          change x ∈ arms.val at hit
          rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
          rcases hit with old | rfl
          · exact w.arms x old
          exact stored⟩) (fun low => absurd low (by omega))
        fun _ other => (other same).elim) ?_
    intro c hit
    rw [backGroup,put_self readGroup] at hit
    cases Option.some.inj hit
    exact same

private theorem family {n : Nat} (start : r.bodies.val = base) (room : base + n ≤ Usize.max)
    {cs : raw.Clauses}
    (inside : ∀ c ∈ cs.branches.val, c.body.val < n ∧ r.patterns.val + c.parameters.val < p)
    (above : base ≤ owner.val)
    (call : lower.Region.family r owner cs t g = .ok h) (ok : Kept base (base+n) p o g) :
    Kept base (base+n) p o h := by
  unfold lower.Region.family at call
  obtain ⟨head?,first,call⟩ := returned call
  cases head? with
  | none => simp at call
  | some head =>
    have mem : head ∈ cs.branches.val := by
      have hit := Result.ok_injective ((RustM4.fetch _ _).symm.trans first)
      rw [deref_val] at hit
      exact List.mem_of_getElem? hit
    obtain ⟨below,list⟩ := inside head mem
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,at_,call⟩ := returned call
      obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,written,call⟩ := returned call
      obtain ⟨_,arm,call⟩ := returned call
      obtain ⟨arms,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have eq := placed start room below at_
      have same := Result.ok_injective (at_.symm.trans (arm_body arm).2)
      have held := Absent.Wiring.arm (r := r) (c := head)
        ⟨lt_of_lt_of_le (by omega) ok.size,list.trans_le ok.heads⟩ arm
      have updated := ok.edit edit {c with kind := .Written, parameters, arms} (by omega)
        (fun w => ⟨w.parent,by intro _ _ _; exact nofun,by
            rw [Result.ok_injective (written.symm.trans (arm_body arm).1)]
            exact held.2,by
            intro x hit
            change x ∈ arms.val at hit
            rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
            rcases hit with old | rfl
            · exact w.arms x old
            exact held⟩)
        (fun _ own x hit => by
          change x ∈ arms.val at hit
          rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
          rcases hit with old | rfl
          · exact own x old
          exact same.symm)
        fun high => absurd high (by omega)
      refine (updated.named names).declare above ?_ stored
      have size := updated.size
      change _ < _
      dsimp only
      omega
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,added,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨one,late,low,kind⟩ := ok.slot (Nat.le_add_right _ _) slot
      (by intro _ _ _; exact nofun)
    obtain ⟨all,still⟩ := branches start room (rest_start _) (by rwa [deref_val]) late low added
      one kind
    exact (all.named names).declare above still stored

/-- What the parser guarantees about the handles of declarations. -/
private structure Written (r : lower.Region) (p : Nat) (tree : raw.Tree) : Prop where
  clauses : ∀ cs ∈ tree.groups.val, ∀ c ∈ cs.branches.val,
    c.body.val < tree.bodies.val.length ∧ r.patterns.val + c.parameters.val < p
  holders : ∀ s ∈ tree.bodies.val, ∀ i j k body,
    raw.Declaration.Assignment i j k body ∈ s.declarations.val → body.val < tree.bodies.val.length
  values : ∀ s ∈ tree.bodies.val, ∀ i body j k,
    raw.Declaration.Property i body j k ∈ s.declarations.val → body.val < tree.bodies.val.length

private theorem members {tree : raw.Tree} (start : r.bodies.val = base)
    (room : base + tree.bodies.val.length ≤ Usize.max) (valid : Written r p tree)
    {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (held : ∃ s ∈ tree.bodies.val, ds ⊆ s.declarations.val) (above : base ≤ owner.val)
    (call : lower.Region.members_loop it r owner t tree g = .ok h)
    (ok : Kept base (base+tree.bodies.val.length) p o g) :
    Kept base (base+tree.bodies.val.length) p o h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons decl ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    obtain ⟨s,mem,sub⟩ := held
    have tail : ∃ s ∈ tree.bodies.val, ds ⊆ s.declarations.val :=
      ⟨s,mem,fun _ hit => sub (List.mem_cons_of_mem _ hit)⟩
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases decl with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,at_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      have low := valid.values s mem _ _ _ _ (sub List.mem_cons_self)
      have eq := placed start room low at_
      have size := ok.size
      refine ih more tail call ((ok.named names).declare above ?_ stored)
      change _ < g.bodies.val.length
      dsimp only
      omega
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,at_,call⟩ := returned call
      obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have low := valid.holders s mem _ _ _ _ (sub List.mem_cons_self)
      have eq := placed start room low at_
      have held := (ok.named names).plain edit {c with assignment := some (.Holder row)}
        (by omega) (fun w => ⟨w.parent,w.head,w.signature,w.arms⟩) rfl rfl
      have size := held.size
      exact ih more tail call ((held.declare above (by dsimp only; omega) stored).assignment
        (Nat.le_add_right _ _) above added)
    | Clauses id =>
      obtain ⟨group,lookup,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        have known : cs ∈ tree.groups.val := by
          have hit := Result.ok_injective ((RustM4.fetch _ _).symm.trans lookup)
          rw [deref_val] at hit
          exact List.mem_of_getElem? hit
        exact ih more tail call (family start room (valid.clauses cs known) above added ok)

private theorem owners {tree : raw.Tree} (start : r.bodies.val = base)
    (room : base + tree.bodies.val.length ≤ Usize.max) (valid : Written r p tree)
    {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ tree.bodies.val.length) (sub : ss ⊆ tree.bodies.val)
    (call : declareAt r t tree it g = .ok h)
    (ok : Kept base (base+tree.bodies.val.length) p o g) :
    Kept base (base+tree.bodies.val.length) p o h := by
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
    have eq := placed start room (n := tree.bodies.val.length) (by omega) body
    exact ih (it := j) tail (by omega) (fun _ hit => sub (List.mem_cons_of_mem _ hit)) call
      (members start room valid (rest_start _)
        ⟨s,sub List.mem_cons_self,fun _ hit => by rwa [deref_val] at hit⟩ (by omega) step ok)

/-- The walk over a whole document. -/
private theorem lowered {cap : Usize} {profile : reader.Profile} {unit : graph.Unit}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d)
    (blank : 0 < g.patterns.val.length) (links : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∃ p, Kept g.bodies.val.length (g.bodies.val.length+d.tree.bodies.val.length) p g h := by
  obtain ⟨held,_⟩ := ParserRoom.Shells.links read
  have slots := ParserRoom.PatternSlots.parsed read
  obtain ⟨u,_,_,_,_,_,count,_,members,shells,empty,stay,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have room := fit.slots.addresses
  change g.bodies.val.length + d.tree.bodies.val.length ≤ Usize.max at room
  have lists := sizes.patterns
  have first : 0 < u.patterns.val.length := by omega
  refine ⟨g.patterns.val.length+d.tree.patterns.val.length,?_⟩
  have fresh : ∀ (i : Nat) a, g.bodies.val.length ≤ i → u.bodies.val[i]? = some a →
      a.module = none ∧ a.arms.val = [] ∧
        Wiring.Body u.bodies.val.length u.patterns.val.length a := by
    intro i a one hit
    have top := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le one
    have entry := List.getElem?_eq_getElem (l := d.tree.bodies.val) (i := k) (by omega)
    obtain ⟨c,at_,kind,_,arms,params,_⟩ := empty k _ entry
    obtain ⟨_,again,_,_,_,own,parent,_⟩ := shells k _ entry
    change u.bodies.val[g.bodies.val.length+k]? = some _ at again
    cases Option.some.inj (again.symm.trans at_)
    cases Option.some.inj (hit.symm.trans at_)
    exact ⟨own,arms,parent,by simp [Absent.Wiring.Direct,kind],by simpa [params] using first,
      by simp [arms]⟩
  have begun : Kept g.bodies.val.length (g.bodies.val.length+d.tree.bodies.val.length)
      (g.patterns.val.length+d.tree.patterns.val.length) g u := by
    refine ⟨count.ge,sizes.patterns.ge,first,?_,fun i a one hit => (fresh i a one hit).2.2,stay,
      fun i a one _ hit => ?_,fun i a one hit => ?_,fun i a one hit => (fresh i a one hit).1⟩
    · rw [members]
      exact fun m mem => (links m mem).trans_le (by omega)
    · rw [(fresh _ _ one hit).2.1]
      exact nofun
    have := (List.getElem?_eq_some_iff.mp hit).choose
    omega
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  exact owners (r := baseOf unit g) (base := g.bodies.val.length) rfl room
    ⟨fun cs hit c mem => ⟨(held.arms cs hit c mem).1,
        Nat.add_lt_add_left (slots.groups cs hit c mem) _⟩,
      fun s hit _ _ _ _ mem => (held.assign hit mem).2,
      fun s hit _ _ _ _ mem => (held.props s hit _ mem _ _ _ _ rfl).1⟩
    rest (by simp [enumerated]) (fun _ hit => hit) pass begun

/-- A document brings only functions that store themselves and families. -/
private theorem own_arms_lowered {cap : Usize} {profile : reader.Profile} {unit : graph.Unit}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d) (prior : OwnArms g)
    (blank : 0 < g.patterns.val.length) (links : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) : OwnArms h := by
  obtain ⟨_,ok⟩ := lowered read blank links index fit call
  intro i a hit kind
  by_cases old : i.val < g.bodies.val.length
  · rw [ok.old _ old] at hit
    exact prior i a hit kind
  by_cases new : i.val < g.bodies.val.length + d.tree.bodies.val.length
  · exact ok.low i a (by omega) new hit
  exact ok.high i a (by omega) hit kind

/-- The bodies and members of an appended document name stored handles, whatever the earlier
bodies hold. -/
theorem lowered_wiring {cap : Usize} {profile : reader.Profile} {unit : graph.Unit}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d)
    (blank : 0 < g.patterns.val.length) (links : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    (∀ (i : Nat) a, g.bodies.val.length ≤ i → h.bodies.val[i]? = some a →
      Wiring.Body h.bodies.val.length h.patterns.val.length a) ∧
    ∀ m ∈ h.members.val, m.body.val < h.bodies.val.length := by
  obtain ⟨_,ok⟩ := lowered read blank links index fit call
  exact ⟨ok.wired,ok.links⟩

/-- An appended document brings no body that is the root of a module. -/
theorem lowered_alone {cap : Usize} {profile : reader.Profile} {unit : graph.Unit}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d)
    (blank : 0 < g.patterns.val.length) (links : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (i : Nat) a, g.bodies.val.length ≤ i → h.bodies.val[i]? = some a → a.module = none :=
  (lowered read blank links index fit call).choose_spec.alone

private theorem patterned {d : raw.Document} {words entry} {x : raw.Pattern} {y : graph.Pattern}
    (pair : Heads.Corresponds r t d words entry x y)
    (valid : ParserRoom.PatternSlots.Nested d.tree.patterns.val.length x) :
    Absent.Wiring.EdgeAt (r.patterns.val+d.tree.patterns.val.length) y := by
  cases x <;> simp only [Heads.Corresponds] at pair
  case Bind | Hole | Text => obtain ⟨_,_,rfl⟩ := pair; exact trivial
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := pair; exact trivial
  case Boolean => subst y; exact trivial
  case Sequence i _ | List i _ =>
    obtain ⟨j,eq,rfl⟩ := pair
    change j.val < r.patterns.val+d.tree.patterns.val.length
    rw [eq]
    exact Nat.add_lt_add_left (show i.val < _ from valid) _

private theorem translated {d : raw.Document} {words id pos xs ys}
    (placed : Heads.Placed r t d words id pos xs ys)
    (valid : ∀ x ∈ xs, ParserRoom.PatternSlots.Nested d.tree.patterns.val.length x) :
    ∀ y ∈ ys, Absent.Wiring.EdgeAt (r.patterns.val+d.tree.patterns.val.length) y := by
  induction placed with
  | nil => simp
  | cons _ pair _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    exact List.forall_mem_cons.mpr ⟨patterned pair head,ih tail⟩

/-- An appended document keeps the handles in pattern lists valid. The published form of this
fact also asks for bodies without an alias. -/
theorem lowered_lists {cap : Usize} {profile : reader.Profile} {unit : graph.Unit}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d) (nested : Absent.Wiring.Nested g)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) : Absent.Wiring.Nested h := by
  obtain ⟨u,prior,data,_,_,_,count,_,_,_,_,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have valid := ParserRoom.PatternSlots.parsed read
  have placed : Absent.Wiring.Placed (baseOf unit g) d.tree u :=
    ⟨(ParserRoom.Shells.links read).1,valid.groups,by simp [baseOf,count],
      by simp [baseOf,sizes.patterns]⟩
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  refine (Absent.Wiring.Full.owners rest (by simp [enumerated]) pass (List.Subset.refl _)
    placed).nested ?_
  intro ps mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [sizes.patterns]
  by_cases old : i < g.patterns.val.length
  · have same := prior.heads _ _ (List.getElem?_eq_getElem old)
    cases Option.some.inj (hit.symm.trans same)
    exact (nested _ (List.getElem_mem old)).later (Nat.le_add_right _ _)
  have top := (List.getElem?_eq_some_iff.mp hit).choose
  have lists := sizes.patterns
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
  have entry := List.getElem?_eq_getElem (l := d.tree.patterns.val) (i := k) (by omega)
  obtain ⟨_,ys,pos,at_,pair⟩ := data.heads k _ entry
  change _ = g.patterns.val.length+k at pos
  rw [pos] at at_
  cases Option.some.inj (hit.symm.trans at_)
  exact translated pair (valid.nested _ (List.getElem_mem _))

/-- A change of a flag or a module leaves the clauses alone. -/
private theorem marked {id unit} (old : OwnArms g) (edit : Marked g h id unit) : OwnArms h := by
  obtain ⟨c,bodies,read,rfl,set⟩ := edit
  intro i a hit kind
  change bodies.val[i.val]? = some a at hit
  rw [set] at hit
  by_cases same : id.val = i.val
  · cases UScalar.eq_of_val_eq same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
    have facts : a.kind = c.kind ∧ a.arms = c.arms := by
      cases unit <;> cases Option.some.inj hit <;> exact ⟨rfl,rfl⟩
    rw [facts.2]
    exact old id c read (by rwa [← facts.1])
  rw [List.getElem?_set_ne same] at hit
  exact old i a hit kind

theorem own_arms_lasting : Lasting OwnArms where
  started {t cap profile ops g h p v d} read stage := by
    obtain ⟨index,budget⟩ := root_budget read stage.first
    have start := ParserRoom.offsets stage.first
    have blank := List.length_eq_zero_iff.mp start.bodies
    have first : OwnArms h := own_arms_lowered read (by intro i a hit; simp [blank] at hit)
      (by rw [start.patterns]; exact Nat.zero_lt_one)
      (by rw [List.length_eq_zero_iff.mp start.members]; exact nofun) index budget stage.appended
    obtain ⟨_,fresh,_⟩ := SourceAdmission.source_prelude_placement stage.install
    intro i a hit kind
    by_cases old : i.val < h.bodies.val.length
    · have same := stage.ready.holds.2.2.1 _ _ (List.getElem?_eq_getElem old)
      cases Option.some.inj (hit.symm.trans same)
      exact first i _ (List.getElem?_eq_getElem old) kind
    rw [(fresh i.val a (Nat.le_of_not_lt old) hit).2]
    exact nofun
  renamed _ old := old
  marked := marked
  spliced {_ _ _ holder _ _} old _ edit := by
    cases holder <;>
    · obtain ⟨_,_,_,rfl,_⟩ := edit
      exact old
  lowered read old form index fit call :=
    own_arms_lowered read old form.sound.blank form.sound.members index fit call
  slotted {g h i} old slot := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨v,push,slot⟩ := returned slot
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective slot)
    intro j a hit kind
    change v.val[j.val]? = some a at hit
    rw [Host.pushedAny push] at hit
    by_cases low : j.val < g.bodies.val.length
    · rw [List.getElem?_append_left low] at hit
      exact old j a hit kind
    rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at hit
    cases List.mem_singleton.mp (List.mem_of_getElem? hit)
    exact nofun

end RustM4.Configured.SourceEntering
