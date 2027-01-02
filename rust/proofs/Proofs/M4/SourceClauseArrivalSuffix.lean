import Proofs.M4.SourceClauseArrivalParse
import Proofs.M4.SourceAppendForest
import Proofs.M4.SourceSheetSpace

/-! A relative version of the forest argument. Only the pattern lists
added by this document need to be a forest. Earlier signatures may share
lists after resolution. Track the width added by the declaration loop
at the same time, with four units per pattern. -/

namespace RustM4.Configured.SourceClauseArrival.Suffix

open Aeneas.Std katlang_kernel RustM2 Lowering
open Absent
open Ownership.HeadLists (children)

local infixl:65 (priority := high) " + " => HAdd.hAdd

def mass (g : graph.Graph) := (g.patterns.val.map fun v => v.val.length).sum

def Known (g : graph.Graph) (k : Nat) :=
  k = 0 ∨ ∃ i : graph.Patterns, i.val = k ∧ Ownership.DeclaredHead g i

variable {base : graph.Graph} {g h v : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {m n : Nat}

private def edges (base : graph.Graph) (g : graph.Graph) :=
  (g.patterns.val.drop base.patterns.val.length).flatMap fun ps => children ps.val

private def Clear (base : graph.Graph) (g : graph.Graph) (id : Nat) :=
  id < g.patterns.val.length ∧ id ∉ edges base g ∧
    (id < base.patterns.val.length → Known base id)

private def Ready (base : graph.Graph) (g : graph.Graph) (a : graph.Algorithm) :=
  Clear base g a.parameters.val ∧ ∀ b ∈ a.arms.val, Clear base g b.patterns.val

private theorem Ready.head (ok : Ready base g a) : Clear base g a.parameters.val := ok.1

private theorem Ready.arms (ok : Ready base g a) : ∀ b ∈ a.arms.val, Clear base g b.patterns.val := ok.2

private structure Safe (base : graph.Graph) (g : graph.Graph) : Prop where
  lower : base.patterns.val.length ≤ g.patterns.val.length
  blank : Clear base g 0
  unique : (edges base g).Nodup
  bounded : ∀ i ∈ edges base g, base.patterns.val.length ≤ i ∧ i < g.patterns.val.length
  stored : ∀ a ∈ g.bodies.val, Ready base g a

private structure Step (base : graph.Graph) (g h : graph.Graph) (fee : Nat := 0) : Prop where
  pays : Safe base g → 4 * mass h ≤ 4 * mass g + fee
  carry : Safe base g → ∀ {i}, Clear base g i → Clear base h i
  keeps : Safe base g → Safe base h

private theorem Step.trans (one : Step base g h m) (two : Step base h v n) : Step base g v (m+n) :=
  ⟨fun safe => by have := one.pays safe; have := two.pays (one.keeps safe); omega,
    fun safe _ ok => two.carry (one.keeps safe) (one.carry safe ok),two.keeps ∘ one.keeps⟩

private theorem Step.under (change : Safe base g → Step base g h n) : Step base g h n :=
  ⟨fun safe => (change safe).pays safe,fun safe => (change safe).carry safe,
    fun safe => (change safe).keeps safe⟩

private theorem Step.raise (step : Step base g h m) (le : m ≤ n) : Step base g h n :=
  ⟨fun safe => (step.pays safe).trans (Nat.add_le_add (le_refl _) le),step.carry,step.keeps⟩

private theorem Step.same (bs : h.bodies = g.bodies) (ps : h.patterns = g.patterns) : Step base g h := by
  refine ⟨fun _ => by rw [mass,ps]; exact le_rfl,?_,fun ok => ⟨by rw [ps]; exact ok.lower,?_,?_,?_,?_⟩⟩
  · intro _ i
    simp [Clear,edges,ps]
  · simpa only [Clear,edges,ps] using ok.blank
  · simpa only [edges,ps] using ok.unique
  · simpa only [edges,ps] using ok.bounded
  intro a hit
  rw [bs] at hit
  have prior := ok.stored _ hit
  constructor
  · simpa only [Clear,edges,ps] using prior.head
  intro b mem
  simpa only [Clear,edges,ps] using prior.arms _ mem

private theorem Step.refl (g) : Step base g g := .same rfl rfl

private theorem Step.names (g : graph.Graph) (w : graph.Names) : Step base g {g with names := w} :=
  .same rfl rfl

private theorem Step.slot {k} (call : graph.Graph.slot g k = .ok (i,h)) : Step base g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨fun _ => le_rfl,fun _ _ x => x,fun ok => ⟨ok.lower,ok.blank,ok.unique,ok.bounded,?_⟩⟩
  intro b hit
  change b ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with seen|rfl
  · exact ok.stored _ seen
  exact ⟨ok.blank,by simp [alloc.vec.Vec.new]⟩

private theorem Step.revise (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm)
    (keep : Ready base g a → Ready base g x) : Step base g (back x) := by
  obtain ⟨get,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨fun _ => le_rfl,fun _ _ v => v,fun ok => ⟨ok.lower,ok.blank,ok.unique,ok.bounded,?_⟩⟩
  exact ParserRoom.slot_update (P := Ready base g) (v := g.bodies) (x := x) (i := i)
    ok.stored (keep (ok.stored _ (List.mem_of_getElem? get)))

private theorem Step.declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Step base g h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (Step.same (base := base) (g := g) (h := {g with members := u}) rfl rfl).trans
    (Step.revise (base := base) edit {x with properties := v} fun old => ⟨old.head,old.arms⟩)

private theorem Step.expression {t site n} (call : graph.Graph.expression g t site = .ok (n,h)) :
    Step base g h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl rfl

private theorem Step.single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) : Step base g h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl rfl

private theorem signed {xs : alloc.vec.Vec graph.Pattern}
    (call : graph.Graph.signature g xs = .ok (i,h)) (lower : base.patterns.val.length ≤ g.patterns.val.length) :
    h.bodies = g.bodies ∧ i.val = g.patterns.val.length ∧
    h.patterns.val.length = g.patterns.val.length + 1 ∧
    edges base h = edges base g ++ children xs.val ∧ mass h = mass g + xs.val.length := by
  obtain ⟨v,equal,position,more,pairs⟩ := Host.Shape.signed call
  refine ⟨by rw [equal],position,by simp [more],?_,?_⟩
  · simp only [edges,more,List.drop_append_of_le_length lower,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,(prior% ForestSigns Configured.Absent.Forest.alike) pairs]
  simp [mass,more,pairs.length_eq]

private theorem Step.pair {x y : alloc.vec.Vec graph.Pattern} {j}
    (first : graph.Graph.signature g x = .ok (i,h))
    (ok : Wiring.Vector 0 x) (child : children y.val = [i.val])
    (second : graph.Graph.signature h y = .ok (j,v)) (safe : Safe base g) :
    Step base g v (4 * (x.val.length + y.val.length)) ∧ Clear base v j.val := by
  have lower := safe.lower
  obtain ⟨bs,pos,len,more,cost⟩ := signed first lower
  obtain ⟨bs',pos',len',more',cost'⟩ := signed (base := base) second (by omega)
  rw [more,Absent.Forest.flat ok,List.append_nil,child] at more'
  have carry : ∀ {k}, Clear base g k → Clear base v k := by
    intro k prior
    obtain ⟨low,no,prev⟩ := prior
    refine ⟨by omega,?_,prev⟩
    rw [more',List.mem_append,List.mem_singleton]
    exact fun hit => hit.elim no (by omega)
  refine ⟨⟨fun _ => by omega,fun _ => carry,fun _ =>
    ⟨by omega,carry safe.blank,?_,?_,?_⟩⟩,by omega,?_,by omega⟩
  · rw [more',List.nodup_append]
    refine ⟨safe.unique,by simp,?_⟩
    intro k hit l mem eq
    have := safe.bounded k hit
    cases List.mem_singleton.mp mem
    omega
  · intro k hit
    rw [more',List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · have := safe.bounded k seen
      omega
    omega
  · intro a hit
    rw [bs',bs] at hit
    have before := safe.stored _ hit
    exact ⟨carry before.head,fun b seen => carry (before.arms b seen)⟩
  rw [more',List.mem_append,List.mem_singleton]
  rintro (old|eq)
  · have := safe.bounded _ old
    omega
  omega

variable {r : lower.Region} {j : graph.Instance}
open Absent.Wiring (Vector)

variable {text : Slice U16} {owner : graph.Instance} {src : graph.Property}
  {sigId : graph.Patterns}

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out))
    (flat : Vector 0 ps) : Step base g h ∧ Vector 0 out := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨.refl _,flat⟩
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨step,ok⟩ := ih more call (flat.add push trivial)
    exact ⟨(Step.names (base := base) _ names).trans step,ok⟩

private theorem Step.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Safe base g → Step base g h (4 * (ps.val.length + 1)) ∧ Clear base h sigId.val := by
  intro safe
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨id,_⟩,first,call⟩ := returned call
  obtain ⟨items,push,call⟩ := returned call
  obtain ⟨start,flat⟩ := capture (rest_start _) read (.empty _)
  have size := (prior% SourceSheetSpace Sheet.SourceSheetSpace.captures) (rest_start _) read
  have single : children items.val = [id.val] := by
    rw [Host.pushedAny push]
    rfl
  obtain ⟨both,clear⟩ := Step.pair (base := base) first flat single call (start.keeps safe)
  refine ⟨(start.trans both).raise ?_,clear⟩
  simp [size.2,Host.pushedAny push]

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h)
    (safe : Safe base g) (valid : Clear base g sigId.val) : Step base g h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨word,names⟩,_,call⟩ := returned call
    obtain ⟨⟨helper,withHelper⟩,fresh,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨f,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,v⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,singleton,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    have put := Step.slot (base := base) fresh
    have read := ((Step.names (base := base) g names).trans put).trans (Step.expression (base := base) value)
    have early := read.trans (Step.single (base := base) bundle)
    have helperChange := Step.revise (base := base) editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
        fun ok => ⟨early.carry safe valid,ok.arms⟩
    have second := Step.slot (base := base) projection
    have start := (early.trans helperChange).trans second
    have operands := ((Step.expression (base := base) callee).trans (Step.expression (base := base) arg)).trans (Step.single (base := base) args)
    have written := (operands.trans (Step.expression (base := base) invoke)).trans (Step.single (base := base) singleton)
    have change := Step.revise (base := base) editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} fun ok =>
        ⟨ok.head,ok.arms⟩
    have after := written.trans change
    have done := (start.trans after).trans (Step.declared (base := base) stored)
    rw [List.length_cons] at bound
    exact done.trans (ih more (by omega) call (done.keeps safe) (done.carry safe valid))

private theorem Step.assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Step base g h (4 * (v.val.length + 1)) := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  apply Step.under
  intro safe
  obtain ⟨init,valid⟩ := Step.unpack (base := base) first safe
  refine (init.trans (projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call (init.keeps safe) valid)).raise ?_
  simp

private def Clause (base : graph.Graph) (r : lower.Region) (g : graph.Graph) (c : raw.Clause) :=
  Clear base g (r.patterns.val + c.parameters.val)

private theorem Clause.later {c} (valid : Clause base r g c) (safe : Safe base g) (more : Step base g h m) :
    Clause base r h c := more.carry safe valid

private theorem arm {c x} (ok : Clause base r g c) (call : lower.Region.arm r c = .ok x) :
    Clear base g x.patterns.val := by
  rw [lower.Region.arm] at call
  obtain ⟨position,entry,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨id,again,slotId⟩ := Heads.signature_at r c.parameters
    (ok.1.le.trans g.patterns.property)
  cases Result.ok_injective (entry.symm.trans again)
  change Clear base g position.val
  rw [slotId]
  exact ok

private theorem append_arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g i = .ok h)
    (safe : Safe base g) (valid : ∀ c ∈ xs, Clause base r g c) : Step base g h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,place,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,push,call⟩ := returned call
    have first := Step.revise (base := base) own {branch with kind := .Branch} fun ok =>
      ⟨ok.head,ok.arms⟩
    have active := (valid head (List.mem_cons_self ..)).later safe first
    have step := Step.revise (base := base) group {family with arms := list} (by
      intro ok
      refine ⟨ok.head,?_⟩
      intro x hit
      change x ∈ list.val at hit
      rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
      rcases hit with seen|rfl
      · exact ok.arms _ seen
      exact arm active place)
    have both := first.trans step
    exact both.trans (ih more call (both.keeps safe) fun c mem => (valid _ (List.mem_cons_of_mem _ mem)).later safe both)

private theorem Step.family {text cs} (call : lower.Region.family r i cs text g = .ok h)
    (safe : Safe base g) (valid : ∀ c ∈ cs.branches.val, Clause base r g c) : Step base g h := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have atHead : cs.branches.val[0]? = some head := by
      simpa [fetch] using read
    have ok := valid _ (List.mem_of_getElem? atHead)
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
      obtain ⟨params,entry,call⟩ := returned call
      obtain ⟨_,place,call⟩ := returned call
      obtain ⟨list,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨_,again,slotId⟩ := Heads.signature_at r head.parameters
        (ok.1.le.trans g.patterns.property)
      cases Result.ok_injective (again.symm.trans entry)
      have step := Step.revise (base := base) edit {old with
        kind := .Written,parameters := params,arms := list} (by
        intro before
        refine ⟨?_,?_⟩
        · change Clear base g params.val
          rw [slotId]
          exact ok
        intro x hit
        change x ∈ list.val at hit
        rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
        rcases hit with seen|rfl
        · exact before.arms _ seen
        exact arm ok place)
      exact (step.trans (.names _ names)).trans (Step.declared (base := base) stored)
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have made := Step.slot (base := base) fresh
    have add := append_arms (rest_start _) rows (made.keeps safe) fun c seen =>
      (valid c (by simpa only [deref_val] using seen)).later safe made
    have step := (made.trans add).trans (.names _ names)
    exact step.trans (Step.declared (base := base) stored)

private def Pool (base : graph.Graph) (r : lower.Region) (tree : raw.Tree) (g : graph.Graph) :=
  ∀ cs ∈ tree.groups.val, ∀ c ∈ cs.branches.val, Clause base r g c

private theorem Pool.later (pool : Pool base r tree g) (safe : Safe base g) (step : Step base g h m) :
    Pool base r tree h := fun cs seen c arm => (pool cs seen c arm).later safe step

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h)
    (safe : Safe base g) (pool : Pool base r tree g) : Step base g h (demand tree ds) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call

    rw [demand,List.map_cons,List.sum_cons]
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have step := (Step.names (base := base) g names).trans (Step.declared (base := base) store)
      refine (step.trans (ih more call (step.keeps safe) (pool.later safe step))).raise ?_
      simp [Lowering.cost,demand]
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨v,read,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := Step.revise (base := base) edit {a with assignment := some (.Holder row)}
        fun old => ⟨old.head,old.arms⟩
      have start := (Step.names (base := base) g names).trans hold
      have first := start.trans (Step.declared (base := base) store)
      have step := first.trans (Step.assignment (base := base) enter)
      refine (step.trans (ih more call (step.keeps safe) (pool.later safe step))).raise ?_
      simp only [raw.Tree.pattern_list,fetch,deref_val,bind_ok] at read
      cases hit : tree.patterns.val[id.val]? with
      | none => simp [hit] at read
      | some xs =>
        simp [hit] at read
        subst v
        simp [Lowering.cost,hit,demand]
        omega
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        have step := Step.family (base := base) start safe (pool cs (List.mem_of_getElem? selected))
        refine (step.trans (ih more call (step.keeps safe) (pool.later safe step))).raise ?_
        simp [Lowering.cost,demand]

private theorem Step.owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h)
    (safe : Safe base g) (pool : Pool base r tree g) : Step base g h (total tree ss) := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound

    have placed := members (rest_start _) step safe pool
    rw [deref_val] at placed
    rw [total,List.map_cons,List.sum_cons]
    exact placed.trans (ih (it := j) tail (by omega) call (placed.keeps safe)
      (pool.later safe placed))

open SourceAdmission ParserRoom

private theorem extended_width {α β : Type} {xs : List (alloc.vec.Vec α)} {old ys : List (alloc.vec.Vec β)}
    (keep : Keeps old ys) (len : ys.length = old.length + xs.length)
    (atRow : ∀ i x, xs[i]? = some x → ∃ y, ys[old.length+i]? = some y ∧
      x.val.length = y.val.length) :
    (ys.map fun v => v.val.length).sum =
      (old.map fun v => v.val.length).sum + (xs.map fun v => v.val.length).sum := by
  obtain ⟨suffix,eq⟩ := List.prefix_iff_getElem?.mpr fun i low =>
    keep i _ (List.getElem?_eq_getElem low)
  rw [←eq,List.length_append,Nat.add_left_cancel_iff] at len
  have widths : suffix.map (·.val.length) = xs.map (·.val.length) := by
    apply List.ext_getElem (by simp [len])
    intro j _ hj
    have low : j < xs.length := by simpa using hj
    obtain ⟨_,at_,same⟩ := atRow j _ (List.getElem?_eq_getElem low)
    rw [←eq,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at at_
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp at_).choose_spec,List.getElem_map,same]
  rw [←eq,List.map_append,List.sum_append,widths]

private theorem initial {t cap profile d unit} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0)
    (room : 0 < g.patterns.val.length)
    (low : ∀ i, Ownership.DeclaredHead g i → i.val < g.patterns.val.length)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    Safe g h ∧ 13 * mass h ≤ 13 * mass g + 2 * (380 * t.val.length + 301) := by
  obtain ⟨u,old,data,_,_,_,count,_,_,_,unused,stay,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have valid := PatternSlots.parsed read
  have claims := PatternSlots.Claims.parsed read
  have size := sizes.patterns
  have all := (prior% SourceAppendForest SourceAdmission.SourceAppendForest.aligned)
    room old data sizes
  have drop : edges g u = (PatternSlots.Claims.descendants d.tree).map
      ((prior% SourceAppendForest SourceAdmission.SourceAppendForest.moved) g.patterns.val.length) := by
    obtain ⟨vs,eq⟩ := List.prefix_iff_getElem?.mpr fun i below =>
      old.heads i _ (List.getElem?_eq_getElem below)
    unfold Forest.edges at all
    rw [←eq,List.flatMap_append,List.append_cancel_left_eq] at all
    rw [edges,←eq,List.drop_left,all]
  have origin : ∀ k ∈ edges g u, ∃ i : Nat, k = g.patterns.val.length + i ∧
      i < d.tree.patterns.val.length ∧ 1 + i ∈ PatternSlots.Claims.descendants d.tree := by
    rw [drop]
    exact fun _ seen => (prior% SourceAppendForest SourceAdmission.SourceAppendForest.fresh)
      room valid seen
  have known : ∀ i, i < g.patterns.val.length → Known g i → Clear g u i := by
    intro i inside before
    refine ⟨by omega,fun use => ?_,fun _ => before⟩
    obtain ⟨_,_,_⟩ := origin _ use
    omega
  have clear : ∀ i, Ownership.DeclaredHead g i → Clear g u i.val :=
    fun i used => known _ (low _ used) (.inr ⟨i,rfl,used⟩)
  have blank := known 0 room (.inl rfl)
  have safe : Safe g u := by
    refine ⟨by omega,blank,?_,?_,?_⟩
    · rw [drop]
      exact claims.children.map fun _ _ => Nat.add_left_cancel
    · intro k hit
      obtain ⟨_,_,_⟩ := origin _ hit
      omega
    intro b seen
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp seen
    by_cases early : k < g.bodies.val.length
    · rw [stay k early] at get
      have mem := List.mem_of_getElem? get
      exact ⟨clear _ ⟨b,mem,.inl rfl⟩,fun x arm => clear _ ⟨b,mem,.inr ⟨x,arm,rfl⟩⟩⟩
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    have inside : k - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨_,atSlot,_,_,arms,params,_⟩ := unused _ _ (List.getElem?_eq_getElem inside)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt early)] at atSlot
    cases Option.some.inj (atSlot.symm.trans get)
    refine ⟨?_,by simp [arms]⟩
    rw [params]
    exact blank
  have pool : Pool g (baseOf unit g) d.tree u := by
    intro cs group c arm
    change Clear g u (g.patterns.val.length + c.parameters.val)
    have lt : c.parameters.val < d.tree.patterns.val.length := valid.groups cs group c arm
    refine ⟨by omega,fun seen => ?_,by omega⟩
    obtain ⟨_,eq,_,hit⟩ := origin _ seen
    exact claims.head group arm (Nat.add_left_cancel eq ▸ hit)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have step := Step.owners tail (by simp [enumerated]) pass safe pool
  refine ⟨step.keeps safe,?_⟩
  have paid := step.pays safe
  have heads : mass u = mass g + headCount d := extended_width old.heads sizes.patterns
    (fun i x hit => by
      obtain ⟨id,y,pos,get,paired⟩ := data.heads i x hit
      rw [pos] at get
      exact ⟨y,get,(prior% SourceSheetSpace Sheet.SourceSheetSpace.placed_width) paired⟩)
  have bound := Meter.covers read
  have rate := Gauge.footprint read clean
  unfold Meter.footprint at rate
  unfold Lowering.allocationCount at bound
  unfold Meter.cells at bound rate
  unfold headCount at heads bound
  omega

open Ownership.HeadLists

private theorem indices (g : graph.Graph) :
    (slotsOf g).map (row g) = g.patterns.val.map (·.val) := by
  apply List.ext_getElem
  · simp [slotsOf]
  intro j hj _
  have low : j < g.patterns.val.length := by simpa [slotsOf] using hj
  simp [slotsOf,row,List.getElem?_eq_getElem low]

/-- Every new declared list is on a disjoint frontier. A reference below
the allocation boundary is the empty list or a previous declared list. -/
theorem frontier {t cap profile d unit} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0)
    (room : 0 < g.patterns.val.length)
    (low : ∀ i, Ownership.DeclaredHead g i → i.val < g.patterns.val.length)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (keep : g.patterns.val <+: h.patterns.val) :
    ∃ slots front, Available h front slots ∧
      (∀ i ∈ front, g.patterns.val.length ≤ i) ∧
      13 * Ownership.total (width h) slots ≤ 2 * (380 * t.val.length + 301) ∧
      ∀ i, Ownership.DeclaredHead h i → Known g i.val ∨ i.val ∈ front := by
  obtain ⟨safe,price⟩ := initial read clean room low index fit call
  let slots := (slotsOf h).drop g.patterns.val.length
  have within : ∀ i, i ∈ slots ↔ g.patterns.val.length ≤ i ∧ i < h.patterns.val.length := by
    intro i
    rw [List.mem_iff_getElem]
    simp only [slots,slotsOf,List.length_drop,List.length_range,List.getElem_drop,List.getElem_range]
    constructor
    · rintro ⟨j,lt,rfl⟩
      omega
    intro hit
    exact ⟨i - g.patterns.val.length,by omega,by omega⟩
  have same : slots.map (row h) =
      (h.patterns.val.drop g.patterns.val.length).map (·.val) := by
    unfold slots
    rw [List.map_drop,indices,← List.map_drop]
  have equal : nested h slots = edges g h := by
    unfold nested edges
    simpa only [List.flatMap_map,Function.comp_def] using congrArg (List.flatMap children) same
  let front := slots.filter fun i => decide (i ∉ edges g h)
  have both : ∀ i, i ∈ front ↔ i ∈ slots ∧ i ∉ edges g h := by intro i; simp [front]
  have once : slots.Nodup := List.nodup_range.drop
  refine ⟨slots,front,⟨?_,?_,once,fun i mem => ((within i).mp mem).2⟩,
    fun i mem => ((within i).mp ((both i).mp mem).1).1,?_,?_⟩
  · rw [equal,List.nodup_append]
    refine ⟨once.filter _,safe.unique,?_⟩
    rintro i active _ kid rfl
    exact ((both i).mp active).2 kid
  · rw [equal]
    intro i hit
    rcases List.mem_append.mp hit with used | kid
    · exact ((both i).mp used).1
    exact (within i).mpr (safe.bounded i kid)
  · have delta : mass h = mass g + Ownership.total (width h) slots := by
      have count := congrArg (List.map List.length) same
      simp only [List.map_map,Function.comp_def] at count
      unfold mass Ownership.total width
      rw [count]
      obtain ⟨xs,eq⟩ := keep
      simp [←eq]
    omega
  intro i used
  have ok : Clear g h i.val := by
    obtain ⟨a,hit,rfl|⟨b,arm,rfl⟩⟩ := used
    · exact (safe.stored _ hit).head
    exact (safe.stored _ hit).arms _ arm
  by_cases earlier : i.val < g.patterns.val.length
  · exact .inl (ok.2.2 earlier)
  exact .inr ((both _).mpr ⟨(within _).mpr ⟨Nat.le_of_not_gt earlier,ok.1⟩,ok.2.1⟩)

end RustM4.Configured.SourceClauseArrival.Suffix
