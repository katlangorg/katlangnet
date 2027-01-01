import Proofs.M4.SourceLocatingSpans
import Proofs.M4.SourceSettlingLists
import Proofs.M4.SourceScheduledTablesNames

/-! Lowering and the native definitions store only names of the word table and
only written places in order. The list of an inferred body stays the empty first
list of the table, because the code writes other lists only into written and
native bodies and into branches. -/

namespace RustM4.Configured.SourceLocating.Stock

open Aeneas.Std katlang_kernel RustM2 Lowering Access.Root
open SourceScheduledTables (Grown interned synthesized spelled part)
open Host.Shape (Alike)

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm} {m n : Nat}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region} {S : graph.Rows → Prop}

/-- The name of a pattern is one of the first `n` words, and its written place is in order. -/
def Good (n : Nat) (p : graph.Pattern) : Prop :=
  (match p.kind with
    | .Bind b => b.name.val < n
    | .Text i => i.val < n
    | _ => True) ∧ Host.Bounds.Located p.written

/-- Every pattern of a list is good. -/
def Listed (n : Nat) (ps : alloc.vec.Vec graph.Pattern) : Prop := ∀ p ∈ ps.val, Good n p

/-- What lowering keeps about the parameter lists of a graph. Every body opens a row with the
property `S`. -/
structure Kept (S : graph.Rows → Prop) (g : graph.Graph) : Prop where
  words : Words.Indexed g.names
  named : ∀ ps ∈ g.patterns.val, Listed g.names.words.val.length ps
  blank : ∃ v, g.patterns.val[0]? = some v ∧ v.val = []
  idle : ∀ a ∈ g.bodies.val, a.kind = .Inferred → a.parameters.val = 0
  zero : S 0#usize
  opened : ∀ a ∈ g.bodies.val, S a.opens

private theorem Good.later {p} (ok : Good m p) (le : m ≤ n) : Good n p := by
  refine ⟨?_,ok.2⟩
  have word := ok.1
  cases kind : p.kind <;> rw [kind] at word <;> first
    | exact trivial
    | exact Nat.lt_of_lt_of_le word le

private theorem Listed.later {ps} (ok : Listed m ps) (le : m ≤ n) : Listed n ps :=
  fun p hit => (ok p hit).later le

private theorem Listed.empty (n) : Listed n (alloc.vec.Vec.new graph.Pattern) := by
  intro p hit
  simp [alloc.vec.Vec.new] at hit

private theorem Listed.add {ps qs p} (ok : Listed n ps) (push : alloc.vec.Vec.push ps p = .ok qs)
    (good : Good n p) : Listed n qs := by
  intro q hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with old | rfl
  · exact ok q old
  exact good

private theorem Listed.parameter {ps qs p k mode} (ok : Listed n ps)
    (make : prelude.parameter k mode = .ok p) (low : k.val < n)
    (push : alloc.vec.Vec.push ps p = .ok qs) : Listed n qs := by
  cases Result.ok_injective make
  exact ok.add push ⟨low,trivial⟩

/-- Only the patterns, the names and the bodies matter. -/
theorem Kept.same (ok : Kept S g) (ps : h.patterns = g.patterns) (ns : h.names = g.names)
    (bs : h.bodies = g.bodies) : Kept S h := by
  obtain ⟨words,named,blank,idle,zero,opened⟩ := ok
  constructor
  · rwa [ns]
  · rwa [ps,ns]
  · rwa [ps]
  · rwa [bs]
  · exact zero
  rwa [bs]

private theorem Kept.grow {w} (ok : Kept S g) (step : Grown g.names w) :
    Kept S {g with names := w} :=
  ⟨step.index,fun ps hit => (ok.named ps hit).later step.size,ok.blank,ok.idle,ok.zero,ok.opened⟩

private theorem made {k} (call : graph.Graph.slot g k = .ok (i,h)) :
    ∃ a : graph.Algorithm, h = {h with names := g.names, patterns := g.patterns} ∧
      h.bodies.val = g.bodies.val ++ [a] ∧ i.val = g.bodies.val.length ∧ a.kind = k ∧
      a.parameters.val = 0 ∧ a.opens = 0#usize := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,rfl,Host.pushedAny push,rfl,rfl,rfl,rfl⟩

private theorem Kept.slot {k} (ok : Kept S g) (call : graph.Graph.slot g k = .ok (i,h)) :
    Kept S h := by
  obtain ⟨a,same,more,_,_,none,shut⟩ := made call
  rw [same]
  refine ⟨ok.words,ok.named,ok.blank,fun x hit kind => ?_,ok.zero,fun x hit => ?_⟩ <;>
    change x ∈ h.bodies.val at hit <;> rw [more,List.mem_append,List.mem_singleton] at hit
  · rcases hit with old | rfl
    · exact ok.idle x old kind
    exact none
  rcases hit with old | rfl
  · exact ok.opened x old
  rw [shut]
  exact ok.zero

/-- The new body keeps its kind until it is written. -/
private theorem kind_of {k} (call : graph.Graph.slot g k = .ok (i,h)) (same : v.bodies = h.bodies)
    (edit : graph.Graph.edit v i = .ok (a,back)) : a.kind = k := by
  obtain ⟨b,_,more,pos,kind,_⟩ := made call
  have found := (SourceImage.PropertyOwners.slotOf edit).1
  rw [same,more,pos,List.getElem?_concat_length] at found
  cases Option.some.inj found
  exact kind

private theorem Kept.own (ok : Kept S g) (call : graph.Graph.edit g i = .ok (a,back)) :
    a.kind = .Inferred → a.parameters.val = 0 :=
  ok.idle a (List.mem_of_getElem? (SourceImage.PropertyOwners.slotOf call).1)

private theorem Kept.revise (ok : Kept S g) (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (fit : x.kind = .Inferred → x.parameters.val = 0)
    (same : x.opens = a.opens := by rfl) : Kept S (back x) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨ok.words,ok.named,ok.blank,fun y hit kind => ?_,ok.zero,fun y hit => ?_⟩ <;>
    rw [Lowering.put,RustM3.write_val] at hit <;>
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact ok.idle y old kind
  · exact fit kind
  · exact ok.opened y old
  rw [same]
  exact ok.opened a (List.mem_of_getElem? read)

/-- A change that keeps the kind and the list of a body. -/
private theorem Kept.touch (ok : Kept S g) (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (kind : x.kind = a.kind) (list : x.parameters = a.parameters)
    (same : x.opens = a.opens := by rfl) : Kept S (back x) :=
  ok.revise call x (by rw [kind,list]; exact ok.own call) same

private theorem Kept.declared {p m} (ok : Kept S g) (call : graph.Graph.declare g p = .ok (m,h)) :
    Kept S h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  have mid : Kept S {g with members := u} := ok.same rfl rfl rfl
  exact mid.touch edit {x with properties := v} rfl rfl

private theorem Kept.expression {t site n} (ok : Kept S g)
    (call : graph.Graph.expression g t site = .ok (n,h)) : Kept S h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.same rfl rfl rfl

private theorem Kept.single {n rows} (ok : Kept S g)
    (call : graph.Graph.single g n = .ok (rows,h)) : Kept S h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.same rfl rfl rfl

/-- The records of a stored list change neither its names nor its places. -/
private theorem recorded (i : Usize) : ∀ ps k, Listed n ps →
    Access.Root.Returns (fun out => Listed n out) (graph.Graph.signature_loop ps i k) := by
  apply graph.Graph.signature_loop.fixpoint_induct i
    (motive := fun loop => ∀ ps k, Listed n ps →
      Access.Root.Returns (fun out => Listed n out) (loop ps k))
  · frame_admissible
  intro loop ih ps k ok out run
  have at_ : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice graph.Pattern)
      ps.slice k = .ok (ps.val[k.val]?,ps.slice.set_opt k) := RustM3.update _ _
  simp only [lift,alloc.vec.Vec.deref_mut,at_,bind_ok,uncurry_apply_pair] at run
  cases read : ps.val[k.val]? with
  | none =>
    simp only [read] at run
    cases Result.ok_injective run
    exact fun p hit => ok p (by rwa [RustM3.Slots.untouched] at hit)
  | some p =>
    simp only [read] at run
    obtain ⟨kind,step,run⟩ := returned run
    have good := ok p (List.mem_of_getElem? read)
    refine ih _ _ (ParserRoom.slot_update (P := Good n) (i := k) (x := {p with kind}) ok ?_) out run
    refine ⟨?_,good.2⟩
    have word := good.1
    cases shape : p.kind <;> rw [shape] at word step
    case Bind b =>
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨c,record,step⟩ := returned step
      cases Result.ok_injective step
      split at record <;> cases Result.ok_injective record <;> exact word
    all_goals
      cases Result.ok_injective step
      exact word

private theorem Kept.signature {xs : alloc.vec.Vec graph.Pattern} {k : graph.Patterns}
    (ok : Kept S g) (call : graph.Graph.signature g xs = .ok (k,h))
    (all : Listed g.names.words.val.length xs) :
    Kept S h ∧ h.bodies = g.bodies ∧ h.names = g.names := by
  rw [graph.Graph.signature] at call
  obtain ⟨v,run,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  have more := Host.pushedAny push
  refine ⟨⟨ok.words,?_,?_,ok.idle,ok.zero,ok.opened⟩,rfl,rfl⟩
  · intro ps hit
    change ps ∈ _ at hit
    rw [more,List.mem_append,List.mem_singleton] at hit
    rcases hit with old | rfl
    · exact ok.named ps old
    exact recorded _ _ _ all _ run
  obtain ⟨w,first,none⟩ := ok.blank
  refine ⟨w,?_,none⟩
  rw [more,List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).choose]
  exact first

variable {text : Slice U16} {owner : graph.Instance} {src : graph.Property}
  {sigId : graph.Patterns}

private theorem bound {b c w} {t : graph.Names} (index : Words.Indexed t)
    (run : lower.Region.binding r b text t = .ok (c,w)) :
    Grown t w ∧ c.name.val < w.words.val.length := by
  unfold lower.Region.binding at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,spelling,run⟩ := returned run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact part index spelling

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) (ok : Kept S g)
    (all : Listed g.names.words.val.length ps) :
    Kept S h ∧ Listed h.names.words.val.length out := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨ok,all⟩
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,bind,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨grow,low⟩ := bound ok.words bind
    exact ih more call (ok.grow grow) ((all.later grow.size).add push ⟨low,trivial⟩)

private theorem Kept.unpack {sigId ps} (ok : Kept S g)
    (call : lower.Region.unpack r ps text g = .ok (sigId,h)) : Kept S h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨ok,all⟩ := capture (rest_start _) read ok (.empty _)
  exact ((ok.signature first all).1.signature call ((Listed.empty _).add push
    ⟨trivial,trivial⟩)).1

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h) (ok : Kept S g) :
    Kept S h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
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
    have early := (((ok.grow (part ok.words spell).1).slot fresh).expression value).single bundle
    have kind := kind_of fresh ((SlotCount.single bundle).trans (SlotCount.scalar value)) editHelper
    have change := early.revise editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
      (fun h => by dsimp only at h; rw [kind] at h; cases h)
    have written := ((((change.slot projection).expression callee).expression arg).single
      args).expression invoke |>.single singleton
    have done := (written.touch editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} rfl rfl).declared stored
    rw [List.length_cons] at bound
    exact ih more (by omega) call done

private theorem Kept.assignment {v : Slice raw.Pattern} (ok : Kept S g)
    (call : lower.Region.assignment r owner src v text g = .ok h) : Kept S h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩) (rest_start _) (by simp) call
    (ok.unpack first)

private theorem append_arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g i = .ok h) (ok : Kept S g) : Kept S h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,_,call⟩ := returned call
    have first := ok.revise own {branch with kind := .Branch} nofun
    exact ih more call (first.touch group {family with arms := list} rfl rfl)

private theorem Kept.family {text cs} (ok : Kept S g)
    (call : lower.Region.family r i cs text g = .ok h) : Kept S h := by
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
      obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have step := ok.revise edit {old with kind := .Written,parameters := params,arms := list}
        nofun
      exact (step.grow (part step.words spell).1).declared stored
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have step := append_arms (rest_start _) rows (ok.slot fresh)
    exact (step.grow (part step.words spell).1).declared stored

variable {tree : raw.Tree}

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) (ok : Kept S g) :
    Kept S h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      exact ih more call ((ok.grow (part ok.words spell).1).declared store)
    | Assignment serial row id b =>
      obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have start := ok.grow (synthesized ok.words spell).1
      have hold := start.touch edit {a with assignment := some (.Holder row)} rfl rfl
      exact ih more call ((hold.declared store).assignment enter)
    | Clauses id =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        exact ih more call (ok.family start)

private theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h) (ok : Kept S g) : Kept S h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact ih (it := j) tail (by omega) call (members (rest_start _) step ok)

private theorem Kept.native {contract a b c} (ok : Kept S g)
    (call : prelude.signature g contract a b c = .ok (i,h)) : Kept S h := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨v,kind,asA⟩,first,call⟩ := returned call
  have one : Kept S v ∧ Listed v.names.words.val.length asA := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,spell,first⟩ := returned first
      obtain ⟨_,get,first⟩ := returned first
      obtain ⟨_,push,first⟩ := returned first
      cases Result.ok_injective first
      obtain ⟨grow,low⟩ := spelled ok.words spell
      exact ⟨ok.grow grow,(Listed.empty _).parameter get low push⟩
    cases Result.ok_injective first
    exact ⟨ok,.empty _⟩
  obtain ⟨one,listA⟩ := one
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨w,asB⟩,second,call⟩ := returned call
  have two : Kept S w ∧ Listed w.names.words.val.length asB := by
    cases flag
    · obtain ⟨⟨_,_⟩,spell,second⟩ := returned second
      obtain ⟨_,get,second⟩ := returned second
      obtain ⟨_,push,second⟩ := returned second
      cases Result.ok_injective second
      obtain ⟨grow,low⟩ := spelled one.words spell
      exact ⟨one.grow grow,(listA.later grow.size).parameter get low push⟩
    cases Result.ok_injective second
    exact ⟨one,listA⟩
  obtain ⟨two,listB⟩ := two
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,asC⟩,third,call⟩ := returned call
  have three : Kept S z ∧ Listed z.names.words.val.length asC := by
    cases flag
    · obtain ⟨⟨_,_⟩,spell,third⟩ := returned third
      obtain ⟨_,get,third⟩ := returned third
      obtain ⟨_,push,third⟩ := returned third
      cases Result.ok_injective third
      obtain ⟨grow,low⟩ := spelled two.words spell
      exact ⟨two.grow grow,(listB.later grow.size).parameter get low push⟩
    cases Result.ok_injective third
    exact ⟨two,listB⟩
  obtain ⟨three,listC⟩ := three
  obtain ⟨⟨_,u⟩,fresh,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have names : u.names = z.names := by
    obtain ⟨_,same,_⟩ := made fresh
    rw [same]
  obtain ⟨stored,same,_⟩ := (three.slot fresh).signature list (by rwa [names])
  have kind := kind_of fresh same edit
  exact stored.revise edit {old with parameters := params}
    (fun h => by dsimp only at h; rw [kind] at h; cases h)

private theorem Kept.member {m word} (ok : Kept S g)
    (call : prelude.member g i word j = .ok (m,h)) : Kept S h := by
  unfold prelude.member at call
  exact ok.declared call

private theorem Kept.register {word contract a b c m} (ok : Kept S g)
    (call : prelude.register g i word contract a b c = .ok (m,h)) : Kept S h := by
  rw [prelude.register] at call
  obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  exact ((ok.grow (spelled ok.words spell).1).native add).member call

private theorem Kept.paired {full short a b} (ok : Kept S g)
    (call : prelude.math g i j full short a b = .ok h) : Kept S h := by
  rw [prelude.math] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  obtain ⟨⟨_,_⟩,pub,call⟩ := returned call
  obtain ⟨⟨_,_⟩,two,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have made := ok.native make
  have first := (made.grow (spelled made.words one).1).member pub
  exact (first.grow (spelled first.words two).1).member plain

variable {root : graph.Instance}

private abbrev Advances (S : graph.Rows → Prop) (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Kept S g → Kept S h) r

private theorem next {word contract a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ i h, Advances S h (f (i,h))) :
    Advances S g (Aeneas.Std.bind (prelude.register g owner word contract a b c) f) := by
  intro t get ok
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact tail m u _ run (ok.register call)

set_option maxHeartbeats 3400000 in
private theorem builtins (g : graph.Graph) (owner : graph.Instance) :
    Advances S g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get ok
  cases Result.ok_injective get
  exact ok

private theorem next_pair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances S h (f h)) :
    Advances S g (Aeneas.Std.bind (prelude.math g owner root word short a b) f) := by
  intro t get ok
  obtain ⟨u,call,run⟩ := returned get
  exact tail u _ run (ok.paired call)

set_option maxHeartbeats 3400000 in
private theorem functions (g : graph.Graph) (owner root : graph.Instance) :
    Advances S g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine next_pair ?_
    intro _
  exact fun _ call ok => ok.paired call

private theorem arguments {it : Iter (alloc.vec.Vec U16)} {xs names ps others qs}
    (rest : Rest it xs) (run : prelude.operation_loop it names ps = .ok (others,qs))
    (index : Words.Indexed names) (all : Listed names.words.val.length ps) :
    Grown names others ∧ Listed others.words.val.length qs := by
  induction xs generalizing it names ps with
  | nil =>
    rw [prelude.operation_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl index,all⟩
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [prelude.operation_loop,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,spell,run⟩ := returned run
    obtain ⟨_,make,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨grow,low⟩ := interned index spell
    obtain ⟨later,list⟩ := ih more run grow.index ((all.later grow.size).parameter make low push)
    exact ⟨grow.trans later,list⟩

private theorem Kept.operation {op} (ok : Kept S g)
    (call : prelude.operation g owner op = .ok h) : Kept S h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
  obtain ⟨⟨names,_⟩,loop,call⟩ := returned call
  have grow := (interned ok.words spell).1
  obtain ⟨more,list⟩ := arguments (rest_start _) loop grow.index (.empty _)
  obtain ⟨⟨_,u⟩,fresh,call⟩ := returned call
  obtain ⟨⟨params,_⟩,store,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  cases Result.ok_injective call
  have same : u.names = names := by
    obtain ⟨_,same,_⟩ := made fresh
    rw [same]
  obtain ⟨stored,bodies,_⟩ := ((ok.grow (grow.trans more)).slot fresh).signature store
    (by rwa [same])
  have kind := kind_of fresh bodies edit
  exact (stored.revise edit {old with parameters := params}
    (fun h => by dsimp only at h; rw [kind] at h; cases h)).member add

private theorem operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) (ok : Kept S g) :
    Kept S h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons op ops ih =>
    obtain ⟨j,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact ih left call (ok.operation put)

/-- The native definitions keep the facts about the lists. -/
theorem installed {ops p} (ok : Kept S h) (call : prelude.install h ops = .ok (p,v)) :
    Kept S v := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,space⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,_⟩,spell,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨extra,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  obtain ⟨⟨_,_⟩,two,call⟩ := returned call
  obtain ⟨⟨_,_⟩,three,call⟩ := returned call
  obtain ⟨⟨_,_⟩,four,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have before := ((builtins base owner _ std (ok.slot first)).register load).slot ns
  have top_ := (before.grow (spelled before.words spell).1).member key
  have all := operations (ops := ops.val) (rest_start _) extensions
    (functions top owner math _ pairs top_)
  have w1 := (spelled all.words one).1
  have w2 := (spelled w1.index two).1
  have w3 := (spelled w2.index three).1
  exact all.grow (w1.trans (w2.trans (w3.trans (spelled w3.index four).1)))

/-- A new inferred body keeps the facts about the lists. -/
theorem slotted {k} (ok : Kept S g) (call : graph.Graph.slot g k = .ok (i,h)) : Kept S h :=
  ok.slot call

private theorem inside {t : graph.Names} {k : graph.Name} {w} (word : Words.Spells t k w) :
    k.val < t.words.val.length := by
  by_contra outside
  rw [Words.Spells,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at word
  cases word

private theorem spells {t : graph.Names} {k : graph.Name} (low : k.val < t.words.val.length) :
    ∃ w, Words.Spells t k w := ⟨_,by rw [Words.Spells,List.getElem?_eq_getElem low]; rfl⟩

/-- A good pattern stays good in a larger word table. -/
theorem embeds {t u : graph.Names} (old : Words.Embeds t u) {p}
    (ok : Good t.words.val.length p) : Good u.words.val.length p := by
  refine ⟨?_,ok.2⟩
  have word := ok.1
  cases kind : p.kind <;> rw [kind] at word <;> try exact trivial
  all_goals
    obtain ⟨_,same⟩ := spells word
    exact inside (old _ _ same)

private theorem fitted {t d words entry p q} (pair : Heads.Corresponds r t d words entry p q)
    (fit : Spans.Fit p) (present : Heads.Present r t d p) : Good words.words.val.length q := by
  cases p <;> simp only [Heads.Corresponds] at pair
  case Bind => obtain ⟨_,word,rfl⟩ := pair; exact ⟨inside word,present.1⟩
  case Hole => obtain ⟨_,word,rfl⟩ := pair; exact ⟨inside word,trivial⟩
  case Text => obtain ⟨_,word,rfl⟩ := pair; exact ⟨inside word,fit⟩
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := pair; exact ⟨trivial,fit⟩
  case Boolean => subst q; exact ⟨trivial,fit⟩
  case Sequence _ s | List _ s =>
    obtain ⟨_,_,rfl⟩ := pair
    refine ⟨trivial,?_⟩
    cases s with
    | none => exact trivial
    | some s => exact fit s rfl

private theorem placed {t d words id pos xs ys} (pair : Heads.Placed r t d words id pos xs ys)
    (fits : ∀ x ∈ xs, Spans.Fit x) (present : ∀ x ∈ xs, Heads.Present r t d x) :
    ∀ y ∈ ys, Good words.words.val.length y := by
  induction pair with
  | nil => simp
  | cons _ first _ ih =>
    obtain ⟨one,fits⟩ := List.forall_mem_cons.mp fits
    obtain ⟨two,present⟩ := List.forall_mem_cons.mp present
    exact List.forall_mem_cons.mpr ⟨fitted first one two,ih fits present⟩

/-- Lowering a document keeps the facts about the lists. -/
theorem lowered {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {cap : Usize}
    {profile : reader.Profile} {region} (read : parser.parse t cap profile = .ok d)
    (prior : Kept S g) (fit : Lowering.Budget unit g t d)
    (scopes : ∀ s ∈ d.tree.bodies.val, ∀ k, Edge (baseOf unit g).bundles s.opens k → S k)
    (call : lower.append unit t d g = .ok (region,h)) : Kept S h := by
  obtain ⟨a,old,data,words,more,_,size,_,_,all,fresh,stay,sizes,run⟩ :=
    initial_keep prior.words fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  refine owners tail (by simp [enumerated]) pass ⟨words,?_,?_,?_,prior.zero,?_⟩
  · intro ps mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    by_cases low : i < g.patterns.val.length
    · cases Option.some.inj ((old.heads i _ (List.getElem?_eq_getElem low)).symm.trans hit)
      exact fun p here => embeds more (prior.named _ (List.getElem_mem low) p here)
    have high := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    have count := sizes.patterns
    have inside : k < d.tree.patterns.val.length := by omega
    have here := List.getElem?_eq_getElem inside
    obtain ⟨_,_,pos,stored,pair⟩ := data.heads k _ here
    change _ = g.patterns.val.length + k at pos
    rw [pos] at stored
    cases Option.some.inj (stored.symm.trans hit)
    have seen := List.mem_of_getElem? here
    exact placed pair (Spans.parsed read _ seen) (fit.tables.heads _ seen)
  · obtain ⟨v,first,none⟩ := prior.blank
    exact ⟨v,old.heads 0 _ first,none⟩
  · intro b mem kind
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    by_cases low : i < g.bodies.val.length
    · rw [stay i low] at hit
      exact prior.idle b (List.mem_of_getElem? hit) kind
    have high := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    have inside : k < d.tree.bodies.val.length := by omega
    obtain ⟨c,stored,empty⟩ := fresh k _ (List.getElem?_eq_getElem inside)
    cases Option.some.inj (stored.symm.trans hit)
    rw [empty.2.2.2.1]
    rfl
  intro b mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  by_cases low : i < g.bodies.val.length
  · rw [stay i low] at hit
    exact prior.opened b (List.mem_of_getElem? hit)
  have high := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
  have inside : k < d.tree.bodies.val.length := by omega
  obtain ⟨c,stored,⟨_,edge,_⟩,_⟩ := all k _ (List.getElem?_eq_getElem inside)
  change a.bodies.val[g.bodies.val.length + k]? = _ at stored
  cases Option.some.inj (stored.symm.trans hit)
  exact scopes _ (List.getElem_mem inside) _ edge

end RustM4.Configured.SourceLocating.Stock
