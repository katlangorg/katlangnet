import Proofs.M4.SourceSettlingNesting
import Proofs.M4.SourceLoadedHeads
import Proofs.M4.ForestLookup

/-! The order of the nested parameter lists survives lowering, the native
definitions and the loader. A document keeps the order of its parser at its
offset. All other new lists are flat, except for the second list of a
deconstruction, which names the flat list stored just before it. -/

namespace RustM4.Configured.SourceSettling.Order

open Aeneas.Std katlang_kernel RustM2 Lowering
open Ownership.HeadLists (children)
open Configured.Absent.Wiring (Vector)
open ParserRoom.PatternSlots.Claims (inner)
open Host.Shape (Alike)

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

/-- A list without nested lists. -/
def Flat (g : graph.Graph) (j : Nat) : Prop :=
  ∀ v, g.patterns.val[j]? = some v → children v.val = []

/-- The patterns of a list name later lists or flat lists. -/
def Ordered (g : graph.Graph) : Prop :=
  ∀ (i : Nat) v, g.patterns.val[i]? = some v → ∀ j ∈ children v.val,
    j < g.patterns.val.length ∧ (i < j ∨ Flat g j)

private structure Step (g h : graph.Graph) : Prop where
  keeps : Ordered g → Ordered h

private theorem Step.trans (one : Step g h) (two : Step h v) : Step g v :=
  ⟨two.keeps ∘ one.keeps⟩

theorem Ordered.same (ok : Ordered g) (ps : h.patterns = g.patterns) : Ordered h := by
  unfold Ordered Flat
  rw [ps]
  exact ok

private theorem Step.same (ps : h.patterns = g.patterns) : Step g h := ⟨fun ok => ok.same ps⟩

private theorem Step.refl (g) : Step g g := .same rfl

private theorem Step.names (g : graph.Graph) (w : graph.Names) : Step g {g with names := w} :=
  .same rfl

private theorem Step.slot {k} (call : graph.Graph.slot g k = .ok (i,h)) : Step g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl

private theorem Step.revise (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) :
    Step g (back x) := by
  unfold graph.Graph.edit at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  exact .same rfl

private theorem Step.declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Step g h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (Step.same (g := g) (h := {g with members := u}) rfl).trans
    (Step.revise edit {x with properties := v})

private theorem Step.expression {t site n} (call : graph.Graph.expression g t site = .ok (n,h)) :
    Step g h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl

private theorem Step.single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) : Step g h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl

/-- One more list, whose patterns name flat lists only. -/
private theorem appended {v : alloc.vec.Vec graph.Pattern}
    (eq : h.patterns.val = g.patterns.val ++ [v])
    (new : ∀ j ∈ children v.val, j < g.patterns.val.length ∧ Flat g j)
    (ok : Ordered g) : Ordered h := by
  have keep : ∀ j, j < g.patterns.val.length → Flat g j → Flat h j := by
    intro j low flat w read
    rw [eq,List.getElem?_append_left low] at read
    exact flat w read
  have size : h.patterns.val.length = g.patterns.val.length + 1 := by simp [eq]
  intro i w read j hit
  rw [eq] at read
  by_cases low : i < g.patterns.val.length
  · rw [List.getElem?_append_left low] at read
    obtain ⟨bound,order⟩ := ok i w read j hit
    exact ⟨by omega,order.imp_right (keep j bound)⟩
  rw [List.getElem?_append_right (by omega)] at read
  have last : i - g.patterns.val.length = 0 := by
    have := (List.getElem?_eq_some_iff.mp read).choose
    simp only [List.length_singleton] at this
    omega
  rw [last] at read
  cases Option.some.inj read
  obtain ⟨bound,flat⟩ := new j hit
  exact ⟨by omega,.inr (keep j bound flat)⟩

private theorem child {p q} (pair : Alike p q) : Patterns.child q = Patterns.child p := by
  unfold Alike at pair
  cases kind : p.kind <;> rw [kind] at pair
  case Bind =>
    obtain ⟨_,eq⟩ := pair
    simp [Patterns.child,eq,kind]
  all_goals
    dsimp only at pair
    simp only [Patterns.child,pair,kind]

private theorem alike {ps qs} (pairs : List.Forall₂ Alike ps qs) : children qs = children ps := by
  induction pairs with
  | nil => rfl
  | cons first _ ih =>
    unfold children at ih ⊢
    rw [List.filterMap_cons,List.filterMap_cons,child first,ih]

private theorem Step.signature {xs : alloc.vec.Vec graph.Pattern} {k : graph.Patterns}
    (call : graph.Graph.signature g xs = .ok (k,h)) (ok : Vector 0 xs) : Step g h := by
  obtain ⟨v,_,_,more,pairs⟩ := Host.Shape.signed call
  refine ⟨appended more ?_⟩
  rw [alike pairs,Absent.Forest.flat ok]
  simp

private theorem Step.pair {xs ys : alloc.vec.Vec graph.Pattern} {k m : graph.Patterns}
    (first : graph.Graph.signature g xs = .ok (k,h)) (ok : Vector 0 xs)
    (child : children ys.val = [k.val]) (second : graph.Graph.signature h ys = .ok (m,v)) :
    Step g v := by
  obtain ⟨w,_,pos,more,pairs⟩ := Host.Shape.signed first
  obtain ⟨_,_,_,more',pairs'⟩ := Host.Shape.signed second
  refine (Step.signature first ok).trans ⟨appended more' ?_⟩
  rw [alike pairs',child]
  intro j hit
  cases List.mem_singleton.mp hit
  refine ⟨by simp [more,pos],fun x read => ?_⟩
  rw [more,pos,List.getElem?_append_right le_rfl,Nat.sub_self] at read
  cases Option.some.inj read
  rw [alike pairs,Absent.Forest.flat ok]

variable {text : Slice U16} {owner : graph.Instance} {src : graph.Property}
  {sigId : graph.Patterns}

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out))
    (flat : Vector 0 ps) : Step g h ∧ Vector 0 out := by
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
    exact ⟨(Step.names _ names).trans step,ok⟩

private theorem Step.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Step g h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨id,_⟩,first,call⟩ := returned call
  obtain ⟨items,push,call⟩ := returned call
  obtain ⟨start,flat⟩ := capture (rest_start _) read (.empty _)
  have single : children items.val = [id.val] := by
    rw [Host.pushedAny push]
    rfl
  exact start.trans (Step.pair first flat single call)

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h) : Step g h := by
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
    have put := Step.slot fresh
    have read := ((Step.names g names).trans put).trans (Step.expression value)
    have early := read.trans (Step.single bundle)
    have helperChange := Step.revise editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
    have second := Step.slot projection
    have start := (early.trans helperChange).trans second
    have operands := ((Step.expression callee).trans (Step.expression arg)).trans (Step.single args)
    have written := (operands.trans (Step.expression invoke)).trans (Step.single singleton)
    have change := Step.revise editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
    have after := written.trans change
    have done := (start.trans after).trans (Step.declared stored)
    rw [List.length_cons] at bound
    exact done.trans (ih more (by omega) call)

private theorem Step.assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Step g h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact (Step.unpack first).trans (projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call)

private theorem append_arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g i = .ok h) : Step g h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,_,call⟩ := returned call
    have first := Step.revise own {branch with kind := .Branch}
    exact (first.trans (Step.revise group {family with arms := list})).trans (ih more call)

private theorem Step.family {text cs} (call : lower.Region.family r i cs text g = .ok h) :
    Step g h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
      obtain ⟨params,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨list,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have step := Step.revise edit {old with
        kind := .Written,parameters := params,arms := list}
      exact (step.trans (.names _ names)).trans (Step.declared stored)
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have made := Step.slot fresh
    have add := append_arms (rest_start _) rows
    have step := (made.trans add).trans (.names _ names)
    exact step.trans (Step.declared stored)

variable {text : Slice U16} {owner : graph.Instance} {tree : raw.Tree}

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Step g h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call

    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have step := (Step.names g names).trans (Step.declared store)
      exact step.trans (ih more call)
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := Step.revise edit {a with assignment := some (.Holder row)}
      have start := (Step.names g names).trans hold
      have first := start.trans (Step.declared store)
      have step := first.trans (Step.assignment enter)
      exact step.trans (ih more call)
    | Clauses id =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have step := Step.family start
        exact step.trans (ih more call)

private theorem Step.owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) : Step g h := by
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

    have placed := members (rest_start _) step
    apply placed.trans
    exact ih (it := j) tail (by omega) call

private theorem Step.native {contract a b c}
    (call : prelude.signature g contract a b c = .ok (i,h)) : Step g h := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨v,_,asA⟩,first,call⟩ := returned call
  have one : Step g v ∧ Vector 0 asA := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,get,first⟩ := returned first
      obtain ⟨_,push,first⟩ := returned first
      cases Result.ok_injective first
      exact ⟨.names _ _,(Vector.empty 0).parameter get push⟩
    cases Result.ok_injective first
    exact ⟨.refl _,(Vector.empty 0)⟩
  obtain ⟨one,flatA⟩ := one
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨w,asB⟩,second,call⟩ := returned call
  have two : Step v w ∧ Vector 0 asB := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,get,second⟩ := returned second
      obtain ⟨_,push,second⟩ := returned second
      cases Result.ok_injective second
      exact ⟨.names _ _,flatA.parameter get push⟩
    cases Result.ok_injective second
    exact ⟨.refl _,flatA⟩
  obtain ⟨two,flatB⟩ := two
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,asC⟩,third,call⟩ := returned call
  have three : Step w z ∧ Vector 0 asC := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,get,third⟩ := returned third
      obtain ⟨_,push,third⟩ := returned third
      cases Result.ok_injective third
      exact ⟨.names _ _,flatB.parameter get push⟩
    cases Result.ok_injective third
    exact ⟨.refl _,flatB⟩
  obtain ⟨three,flatC⟩ := three
  obtain ⟨⟨_,_⟩,newBody,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have base := (((one.trans two).trans three).trans (Step.slot newBody))
  have stored := Step.signature list flatC
  exact (base.trans stored).trans (Step.revise edit {old with parameters := params})

private theorem Step.member {m word} (call : prelude.member g i word j = .ok (m,h)) : Step g h := by
  unfold prelude.member at call
  exact Step.declared call

private theorem Step.register {word contract a b c m}
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Step g h := by
  rw [prelude.register] at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  have change := Step.native add
  exact ((Step.names g names).trans change).trans (Step.member call)

private theorem Step.paired {full short a b}
    (call : prelude.math g i j full short a b = .ok h) : Step g h := by
  rw [prelude.math] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,z⟩,pub,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have made := Step.native make
  have one := Step.member pub
  have first := (made.trans (.names v names)).trans one
  exact (first.trans (.names z lower)).trans (Step.member plain)

variable {owner root : graph.Instance}

private abbrev Advances (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Step g h) r

private theorem next {word contract a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ i h, Advances h (f (i,h))) :
    Advances g (Aeneas.Std.bind (prelude.register g owner word contract a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact (Step.register call).trans (tail m u _ run)

set_option maxHeartbeats 3400000 in
private theorem Step.builtins (g : graph.Graph) (owner : graph.Instance) :
    Advances g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get
  cases Result.ok_injective get
  exact .refl _

private theorem next_pair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances h (f h)) :
    Advances g (Aeneas.Std.bind (prelude.math g owner root word short a b) f) := by
  intro t get
  obtain ⟨u,call,run⟩ := returned get
  exact (Step.paired call).trans (tail u _ run)

set_option maxHeartbeats 3400000 in
private theorem Step.functions (g : graph.Graph) (owner root : graph.Instance) :
    Advances g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine next_pair ?_
    intro _
  exact fun _ call => Step.paired call

private theorem flat_arguments {it : Iter (alloc.vec.Vec U16)} {xs names inList outNames outList}
    (rest : Rest it xs)
    (run : prelude.operation_loop it names inList = .ok (outNames,outList))
    (ok : Vector 0 inList) : Vector 0 outList := by
  induction xs generalizing it names inList with
  | nil =>
    rw [prelude.operation_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [prelude.operation_loop,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,make,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    exact ih more run (ok.parameter make push)

private theorem Step.operation {op} (call : prelude.operation g owner op = .ok h) : Step g h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨names,_⟩,loop,call⟩ := returned call
  have flat := flat_arguments (rest_start _) loop (.empty 0)
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  cases Result.ok_injective call
  have base := (Step.names g names).trans (Step.slot fresh)
  have saved := Step.signature list flat
  exact ((base.trans saved).trans (Step.revise edit {old with parameters := params})).trans
    (Step.member add)

private theorem Step.operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Step g h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons op ops ih =>
    obtain ⟨j,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact (Step.operation put).trans (ih left call)

private theorem Step.install {ops p} (call : prelude.install h ops = .ok (p,v)) :
    Step h v := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,space⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨extra,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,last⟩,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have start := Step.slot first
  have built := (start.trans (Step.builtins base owner _ std)).trans (Step.register load)
  have made := Step.slot ns
  have before := ((built.trans made).trans (.names space names)).trans (Step.member key)
  have all := (before.trans (Step.functions top owner math _ pairs)).trans
    (Step.operations (ops := ops.val) (rest_start _) extensions)
  exact all.trans (.names extra last)

private theorem edge {t d words entry p q c} {k n : Nat}
    (pair : Heads.Corresponds r t d words entry p q) (after : Nesting.Kid k p)
    (inside : ∀ i, inner p = some i → i.val < n) (eq : Patterns.child q = some c) :
    r.patterns.val + k < c.val ∧ c.val < r.patterns.val + n := by
  cases p <;> simp only [Heads.Corresponds] at pair
  case Bind | Hole | Text => obtain ⟨_,_,rfl⟩ := pair; cases eq
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := pair; cases eq
  case Boolean => subst q; cases eq
  case Sequence i _ | List i _ =>
    obtain ⟨j,at_,rfl⟩ := pair
    cases eq
    have one : k < i.val := after
    have two := inside i rfl
    omega

private theorem placed {t d words id pos xs ys} {k n : Nat}
    (pair : Heads.Placed r t d words id pos xs ys) (after : ∀ x ∈ xs, Nesting.Kid k x)
    (inside : ∀ x ∈ xs, ∀ i, inner x = some i → i.val < n) :
    ∀ j ∈ children ys, r.patterns.val + k < j ∧ j < r.patterns.val + n := by
  induction pair with
  | nil => simp [children]
  | cons _ first _ ih =>
    intro j hit
    obtain ⟨q,mem,step⟩ := List.mem_filterMap.mp hit
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp after
    obtain ⟨two,others⟩ := List.forall_mem_cons.mp inside
    rcases List.mem_cons.mp mem with rfl|more
    · obtain ⟨c,eq,rfl⟩ := Option.map_eq_some_iff.mp step
      exact edge first one two eq
    exact ih rest others j (List.mem_filterMap.mpr ⟨q,more,step⟩)

/-- Lowering a document keeps the order. -/
theorem lowered {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {cap : Usize}
    {profile : reader.Profile} {region} (read : parser.parse t cap profile = .ok d)
    (prior : Ordered g) (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (region,h)) : Ordered h := by
  obtain ⟨a,old,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  refine (Step.owners tail (by simp [enumerated]) pass).keeps ?_
  have count := sizes.patterns
  have order := Nesting.parsed read
  have valid := ParserRoom.PatternSlots.parsed read
  intro i v hit j mem
  by_cases low : i < g.patterns.val.length
  · cases Option.some.inj ((old.heads i _ (List.getElem?_eq_getElem low)).symm.trans hit)
    obtain ⟨bound,more⟩ := prior i _ (List.getElem?_eq_getElem low) j mem
    refine ⟨by omega,more.imp_right fun flat w read => ?_⟩
    cases Option.some.inj ((old.heads j _ (List.getElem?_eq_getElem bound)).symm.trans read)
    exact flat _ (List.getElem?_eq_getElem bound)
  have high := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
  have inside : k < d.tree.patterns.val.length := by omega
  have here := List.getElem?_eq_getElem inside
  obtain ⟨_,_,pos,stored,pair⟩ := data.heads k _ here
  change _ = g.patterns.val.length + k at pos
  rw [pos] at stored
  cases Option.some.inj (stored.symm.trans hit)
  have known := placed (n := d.tree.patterns.val.length) pair (order k _ here) (by
    intro x seen c own
    have limit := valid.nested _ (List.mem_of_getElem? here) x seen
    cases x <;> cases own <;> exact limit) j mem
  change g.patterns.val.length + k < j ∧ j < g.patterns.val.length + _ at known
  exact ⟨by omega,.inl known.1⟩

/-- The native definitions keep the order. -/
theorem installed {ops p} (call : prelude.install h ops = .ok (p,v)) (ok : Ordered h) :
    Ordered v := (Step.install call).keeps ok

/-- A new body keeps the order. -/
theorem slotted {k} (call : graph.Graph.slot g k = .ok (i,h)) (ok : Ordered g) : Ordered h :=
  (Step.slot call).keeps ok

end RustM4.Configured.SourceSettling.Order
