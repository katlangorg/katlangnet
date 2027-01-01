import Proofs.M4.AbsentCoverage
import Proofs.M4.HostShape
import Relations.Fragment
import Relations.M4.HostCost

/-! Space for the graph returned by acquisition with no module table or registered
operations. The bounds concern the extracted Lean definitions of parse and acquire.

The structural estimate comes from `Configured.Absent`. For the link estimate,
`Lowering.allocationCount` covers the source nodes, the lengths of the pattern
lists and the declaration pass. That leaves only the widths of the original
bundles and comparison chains to bound separately. -/

namespace RustM4.Sheet.SourceSheetSpace

open Aeneas.Std katlang_kernel RustM2 Lowering
open Configured.Absent (Growth)
open ParserRoom

variable {g h u : graph.Graph} {i j : graph.Instance} {r : lower.Region}
  {t : Text} {d : raw.Document} {p : Parsed} {l : Loaded}

/-- Track the whole link charge and the member table separately. Long
source rows count only towards links. -/
private structure Added (g h : graph.Graph) (n : Nat) : Prop where
  members : h.members.val.length ≤ g.members.val.length + n
  links : HostRules.linkUnits h ≤ HostRules.linkUnits g + n

variable {m n : Nat}

private theorem Added.trans (a : Added g h m) (b : Added h u n) : Added g u (m+n) :=
  ⟨b.members.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right a.members _),
    b.links.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right a.links _)⟩

private theorem Added.raise (a : Added g h m) (le : m ≤ n) : Added g h n :=
  ⟨a.members.trans (Nat.add_le_add_left le _),a.links.trans (Nat.add_le_add_left le _)⟩

private theorem Added.refl (g) : Added g g 0 := ⟨le_rfl,le_rfl⟩

private theorem Added.names (g : graph.Graph) (names) : Added g {g with names} 0 :=
  ⟨le_rfl,le_rfl⟩

private theorem slot {k} (run : graph.Graph.slot g k = .ok (i,h)) : Added g h 0 := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨le_rfl,le_rfl⟩

private theorem edited {a back} (run : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : Added g (back x) 0 := by
  rw [(SourceImage.PropertyOwners.slotOf run).2]
  exact ⟨le_rfl,le_rfl⟩

private theorem declared {q id} (run : graph.Graph.declare g q = .ok (id,h)) :
    Added g h 1 := by
  rw [graph.Graph.declare] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,atId,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [(SourceImage.PropertyOwners.slotOf atId).2]
  constructor <;> simp [HostRules.linkUnits,put,Host.pushedAny push]
  omega

private theorem signature {ps id} (run : graph.Graph.signature g ps = .ok (id,h)) :
    Added g h ps.val.length := by
  obtain ⟨v,same,_,table,pairs⟩ := Host.Shape.signed run
  rw [same]
  refine ⟨Nat.le_add_right _ _,?_⟩
  simp [HostRules.linkUnits,table,← pairs.length_eq]
  omega

private theorem expression {e site id} (run : graph.Graph.expression g e site = .ok (id,h)) :
    Added g h 1 := by
  rw [graph.Graph.expression] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨Nat.le_succ _,?_⟩
  simp [HostRules.linkUnits,Host.pushedAny push]
  omega

private theorem singleton {x id} (run : graph.Graph.single g x = .ok (id,h)) :
    Added g h 1 := by
  rw [graph.Graph.single] at run
  obtain ⟨_,one,run⟩ := returned run
  rw [graph.Graph.bundle] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨Nat.le_succ _,?_⟩
  simp [HostRules.linkUnits,Host.pushedAny push,Host.pushedAny one]
  omega

/-! ### Declaration lowering -/

variable {owner : graph.Instance} {src : graph.Property} {sigId : graph.Patterns}

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (run : lower.Region.unpack_loop it r t g ps = .ok (h,out)) :
    Added g h 0 ∧ out.val.length = ps.val.length + xs.length := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨.refl _,rfl⟩
  | cons p xs ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at run
    cases p <;> try solve | simp at run
    obtain ⟨⟨_,names⟩,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨step,len⟩ := ih tail run
    refine ⟨(Added.names g names).trans step,?_⟩
    simp [Host.pushedAny push] at len ⊢
    omega

/-- The two new signatures are a copy of the target list and one unpack pattern. -/
private theorem unpack {ps} (run : lower.Region.unpack r ps t g = .ok (sigId,h)) :
    Added g h (ps.val.length + 1) := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at run
  obtain ⟨⟨_,_⟩,copy,run⟩ := returned run
  obtain ⟨⟨_,_⟩,inner,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨step,len⟩ := captures (rest_start _) copy
  simpa [len,Host.pushedAny one] using (step.trans (signature inner)).trans (signature run)

/-- Each target contributes four expressions, three singleton rows (helper
output, call arguments, wrapper output) and one member for the wrapper. -/
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (run : lower.Region.assignment_loop it r owner src t g sigId = .ok h) :
    Added g h (8 * xs.length) := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _
  | cons p xs ih =>
    obtain ⟨j,get,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at run
    cases p <;> try solve | simp at run
    obtain ⟨⟨_,names⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,helper,run⟩ := returned run
    obtain ⟨⟨_,_⟩,value,run⟩ := returned run
    obtain ⟨⟨_,_⟩,output,run⟩ := returned run
    obtain ⟨⟨_,_⟩,binding,run⟩ := returned run
    obtain ⟨⟨_,_⟩,projection,run⟩ := returned run
    obtain ⟨⟨_,_⟩,callee,run⟩ := returned run
    obtain ⟨⟨_,_⟩,arg,run⟩ := returned run
    obtain ⟨⟨_,_⟩,args,run⟩ := returned run
    obtain ⟨⟨_,_⟩,invoke,run⟩ := returned run
    obtain ⟨⟨_,_⟩,rows,run⟩ := returned run
    obtain ⟨⟨_,_⟩,wrapper,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,store,run⟩ := returned run
    have start := ((Added.names g names).trans (slot helper)).trans (expression value)
    have body := ((singleton output).trans (edited binding _)).trans (slot projection)
    have call := ((expression callee).trans (expression arg)).trans (singleton args)
    have result := ((expression invoke).trans (singleton rows)).trans
      ((edited wrapper _).trans (declared store))
    have step : Added g _ 8 := ((start.trans body).trans call).trans result
    rw [List.length_cons] at bound
    exact (step.trans (ih tail (by omega) run)).raise (by simp; omega)

/-- The caller separately charges the holder member. The two signatures and
eight links per target fit in the remaining assignment budget. -/
private theorem assignment {v : Slice raw.Pattern}
    (run : lower.Region.assignment r owner src v t g = .ok h) :
    Added g h (v.val.length + 1 + 8 * v.val.length) := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  obtain ⟨⟨_,_⟩,first,run⟩ := returned run
  exact (unpack first).trans (projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) run)

private theorem arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (run : lower.Region.family_loop it r g i = .ok h) : Added g h 0 := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _
  | cons c xs ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,branch,run⟩ := returned run
    obtain ⟨⟨_,_⟩,group,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact (edited branch _).trans ((edited group _).trans (ih tail run))

private theorem family {cs} (run : lower.Region.family r owner cs t g = .ok h) :
    Added g h 1 := by
  rw [lower.Region.family] at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,names⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,store,run⟩ := returned run
      cases Result.ok_injective run
      exact (edited edit _).trans ((Added.names _ names).trans (declared store))
    obtain ⟨⟨_,_⟩,fresh,run⟩ := returned run
    simp only [core.slice.Slice.iter,bind_ok] at run
    obtain ⟨_,group,run⟩ := returned run
    obtain ⟨⟨_,names⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,store,run⟩ := returned run
    cases Result.ok_injective run
    exact ((slot fresh).trans (arms (rest_start _) group)).trans
      ((Added.names _ names).trans (declared store))

variable {tree : raw.Tree}

/-- Charge the actual table lookup, using the existing lowering budget even
for declarations in scopes unreachable from the root. -/
private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (run : lower.Region.members_loop it r owner t tree g = .ok h) :
    Added g h (demand tree ds) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _
  | cons q ds ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at run
    rw [demand,List.map_cons,List.sum_cons]
    cases q with
    | Property =>
      obtain ⟨⟨_,names⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,store,run⟩ := returned run
      exact ((Added.names g names).trans (declared store)).trans (ih tail run)
    | Clauses =>
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => simp at run
      | some cs =>
        obtain ⟨_,step,run⟩ := returned run
        exact (family step).trans (ih tail run)
    | Assignment _ _ id _ =>
      obtain ⟨⟨_,names⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
      obtain ⟨⟨_,_⟩,store,run⟩ := returned run
      obtain ⟨v,read,run⟩ := returned run
      obtain ⟨_,step,run⟩ := returned run
      have holder := (Added.names g names).trans ((edited edit _).trans (declared store))
      refine ((holder.trans (assignment step)).raise ?_).trans (ih tail run)
      simp only [raw.Tree.pattern_list,fetch,deref_val,bind_ok] at read
      cases hit : tree.patterns.val[id.val]? with
      | none => simp [hit] at read
      | some xs =>
        simp [hit] at read
        subst v
        simp [cost,hit]
        omega

private theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (run : declareAt r t tree it g = .ok h) : Added g h (total tree ss) := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _
  | cons s ss ih =>
    obtain ⟨j,get,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,step,run⟩ := returned run
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    rw [total,List.map_cons,List.sum_cons]
    exact (members (iterates s.declarations) step).trans (ih (it := j) tail (by omega) run)

/-! ### Native prelude -/

/-- A builtin signature has at most three parameters. Each optional word
can increase the width by only one. -/
private theorem native {contract a b c}
    (run : prelude.signature g contract a b c = .ok (i,h)) : Added g h 3 := by
  unfold prelude.signature at run
  obtain ⟨flag,_,run⟩ := returned run
  obtain ⟨⟨v,_,x⟩,first,run⟩ := returned run
  have one : Added g v 0 ∧ x.val.length ≤ 1 := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,push,first⟩ := returned first
      cases Result.ok_injective first
      exact ⟨.names _ _,by simp [Host.pushedAny push]⟩
    cases Result.ok_injective first
    exact ⟨.refl _,by simp⟩
  obtain ⟨flag,_,run⟩ := returned run
  obtain ⟨⟨w,y⟩,second,run⟩ := returned run
  have two : Added v w 0 ∧ y.val.length ≤ x.val.length + 1 := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨_,push,second⟩ := returned second
      cases Result.ok_injective second
      exact ⟨.names _ _,by simp [Host.pushedAny push]⟩
    cases Result.ok_injective second
    exact ⟨.refl _,Nat.le_succ _⟩
  obtain ⟨flag,_,run⟩ := returned run
  obtain ⟨⟨u,z⟩,third,run⟩ := returned run
  have three : Added w u 0 ∧ z.val.length ≤ y.val.length + 1 := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨_,push,third⟩ := returned third
      cases Result.ok_injective third
      exact ⟨.names _ _,by simp [Host.pushedAny push]⟩
    cases Result.ok_injective third
    exact ⟨.refl _,Nat.le_succ _⟩
  obtain ⟨⟨_,_⟩,fresh,run⟩ := returned run
  obtain ⟨⟨_,_⟩,store,run⟩ := returned run
  obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have allocated := ((one.1.trans two.1).trans three.1).trans (slot fresh)
  exact ((allocated.trans (signature store)).trans (edited edit _)).raise (by omega)

private theorem register {word contract a b c id}
    (run : prelude.register g i word contract a b c = .ok (id,h)) : Added g h 4 := by
  rw [prelude.register] at run
  obtain ⟨⟨_,names⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  exact ((Added.names g names).trans (native make)).trans (declared run)

private theorem paired {full short a b}
    (run : prelude.math g i j full short a b = .ok h) : Added g h 5 := by
  rw [prelude.math] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,v⟩,make,run⟩ := returned run
  obtain ⟨⟨_,names⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,pub,run⟩ := returned run
  obtain ⟨⟨_,lower⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,plain,run⟩ := returned run
  cases Result.ok_injective run
  have first := ((native make).trans (.names v names)).trans (declared pub)
  exact (first.trans (.names u lower)).trans (declared plain)

private abbrev Adds (g : graph.Graph) (n : Nat) (run : Result graph.Graph) :=
  Access.Root.Returns (fun h => Added g h n) run

private theorem next {word k a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ id h, Adds h n (f (id,h))) :
    Adds g (n+4) (Aeneas.Std.bind (prelude.register g owner word k a b c) f) := by
  intro u get
  obtain ⟨⟨id,h⟩,step,run⟩ := returned get
  exact ((register step).trans (tail id h _ run)).raise (by omega)

private theorem builtins (g : graph.Graph) (i : graph.Instance) :
    Adds g 88 (prelude.builtins g i) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro u get
  cases Result.ok_injective get
  exact .refl _

private theorem pair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Adds h n (f h)) :
    Adds g (n+5) (Aeneas.Std.bind (prelude.math g i j word short a b) f) := by
  intro u get
  obtain ⟨h,step,run⟩ := returned get
  exact ((paired step).trans (tail h _ run)).raise (by omega)

private theorem mathematics (g : graph.Graph) (i j : graph.Instance) :
    Adds g 105 (prelude.mathematics g i j) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine pair ?_
    intro _
  exact fun _ run => paired run

variable {ops : Slice prelude.Operation} {q : prelude.Prelude}

/-- The 22 builtins and the load directive cost at most four each.
Math contributes one namespace member and 21 pairs at five each, since
each pair has two names and shares a single signature. -/
private theorem install (blank : ops.val = [])
    (run : prelude.install g ops = .ok (q,h)) : Added g h 198 := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
  obtain ⟨⟨root,base⟩,first,run⟩ := returned run
  obtain ⟨_,std,run⟩ := returned run
  obtain ⟨⟨_,_⟩,load,run⟩ := returned run
  obtain ⟨⟨math,space⟩,ns,run⟩ := returned run
  obtain ⟨⟨_,names⟩,_,run⟩ := returned run
  obtain ⟨⟨_,top⟩,key,run⟩ := returned run
  obtain ⟨_,pairs,run⟩ := returned run
  obtain ⟨extra,extensions,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,lastName⟩,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have empty := rest_start ops
  rw [blank] at empty
  rw [prelude.install_loop,exhausted empty,bind_ok] at extensions
  cases Result.ok_injective extensions
  have init := ((slot first).trans (builtins base root _ std)).trans (register load)
  have named := ((init.trans (slot ns)).trans (.names space names)).trans (declared key)
  exact (named.trans (mathematics top root math _ pairs)).trans (.names _ lastName)

/-! ### Physical tables and acquisition -/

/-- A reserved empty vector followed by exactly one vector per source row.
Comparing the lengths of both tables excludes any unaccounted suffix. -/
private theorem copied {α β : Type} {xs : List (alloc.vec.Vec α)} {old ys : List (alloc.vec.Vec β)}
    (blank : old.map (·.val) = [[]]) (keep : Keeps old ys)
    (len : ys.length = old.length + xs.length)
    (atRow : ∀ i x, xs[i]? = some x → ∃ y, ys[old.length+i]? = some y ∧
      x.val.length = y.val.length) :
    (ys.map fun v => v.val.length).sum = (xs.map fun v => v.val.length).sum := by
  have size : old.length = 1 := by simpa using congrArg List.length blank
  suffices ys.map (fun v => v.val.length) = 0 :: xs.map (fun v => v.val.length) by
    simp [this]
  apply List.ext_getElem
  · simp [len,size,Nat.add_comm]
  intro j hj _
  have low : j < ys.length := by simpa using hj
  cases j with
  | zero =>
    have get := List.getElem?_eq_getElem (show 0 < old.length by omega)
    have hit := keep _ _ get
    have mem : old[0].val ∈ old.map (·.val) := List.mem_map_of_mem (List.getElem_mem ..)
    rw [blank,List.mem_singleton] at mem
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp hit).choose_spec,mem]
    rfl
  | succ k =>
    have inside : k < xs.length := by omega
    obtain ⟨_,hit,eq⟩ := atRow k _ (List.getElem?_eq_getElem inside)
    rw [size,Nat.add_comm] at hit
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp hit).choose_spec,
      List.getElem_cons_succ,List.getElem_map,eq]

private theorem placed_width {words id pos xs ys}
    (pairs : Heads.Placed r t d words id pos xs ys) : xs.length = ys.length := by
  induction pairs with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

private theorem chain_width
    {xs : List (alloc.vec.Vec raw.Link)} {ys : List (alloc.vec.Vec graph.Link)}
    (pairs : List.Forall₂ (fun x y => List.Forall₂ (Link r) x.val y.val) xs ys) :
    (ys.map fun v => v.val.length).sum = (xs.map fun v => v.val.length).sum := by
  induction pairs with
  | nil => rfl
  | cons step _ ih => simp only [List.map_cons,List.sum_cons,step.length_eq,ih]

/-- Split the append immediately before the declarations. Its first part
transports even the unused vectors. Its second part pays for the synthetic
ones out of the same declaration budget as the parser. -/
private theorem lowered (first : graph.Graph.empty = .ok g) (budget : Budget 0#usize g t d)
    (run : lower.append 0#usize t d g = .ok (baseOf 0#usize g,h)) :
    h.members.val.length ≤ total d.tree d.tree.bodies.val ∧
    HostRules.linkUnits h ≤ (d.tree.bundles.val.map fun v => v.val.length).sum +
      (d.tree.links.val.map fun v => v.val.length).sum + allocationCount d := by
  obtain ⟨_,start,index,_,_,empty,_,rows,patterns⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans first)
  obtain ⟨_,links,pairs⟩ := Configured.Absent.appended_links index budget.tables run
  obtain ⟨a,prior,data,_,_,_,_,_,same,_,_,_,sizes,pass⟩ :=
    initial_keep index budget.tables budget.slots
  rw [pass] at run
  obtain ⟨_,decls,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have room : (enumerated d.tree.bodies).count.val + d.tree.bodies.val.length ≤ Usize.max :=
    by simp [enumerated]
  have charge := owners rest room decls
  have items := copied rows prior.rows sizes.rows fun i x hit => by
    obtain ⟨y,get,paired⟩ := data.rows i x hit
    exact ⟨y,get,paired.length_eq⟩
  have heads := copied patterns prior.heads sizes.patterns fun i x hit => by
    obtain ⟨id,y,pos,get,paired⟩ := data.heads i x hit
    rw [pos] at get
    exact ⟨y,get,placed_width paired⟩
  have fixed := (Growth.owners rest room decls).links
  have base := offsets first
  refine ⟨by simpa [same,empty] using charge.members,charge.links.trans ?_⟩
  unfold HostRules.linkUnits allocationCount headCount
  rw [same,empty,List.length_nil,sizes.nodes,base.nodes,items,heads,← fixed,links,
    List.length_eq_zero_iff.mp base.links,List.nil_append,chain_width pairs]
  omega

variable {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}

/-- Bounds before imposing any limit on the combined bundle and comparison
widths. These hold for every parsed document, including recovery. Two
sentinels use four structural cells, the prelude adds at most 200, and
the unavailable-module path adds a single recovery body. -/
theorem acquired_bounds (read : parser.parse t cap profile = .ok d) (blank : ops.val = [])
    (got : acquire t d profile ops policy none = .ok l) :
    HostRules.nodeUnits l.program ≤ 3 * Meter.cells d.tree + 403 ∧
    HostRules.linkUnits l.program ≤ (d.tree.bundles.val.map fun v => v.val.length).sum +
      (d.tree.links.val.map fun v => v.val.length).sum + Meter.cells d.tree + 198 ∧
    Host.Storage.cells l.program ≤ 2 * Meter.cells d.tree + 205 ∧
    l.program.members.val.length ≤ Meter.cells d.tree + 198 := by
  have fit : CallerTables.Fits ops none := CallerTables.empty blank rfl
  obtain ⟨_,_,again,first,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (SourceImage.allocation_room read) fit)
  obtain ⟨safe,limit⟩ := Configured.Absent.indexed stage fit read (Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,recovery⟩ := Configured.Absent.loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans got)
  have extra := (install blank stage.install).trans (slot recovery)
  obtain ⟨members,links⟩ := lowered first budget stage.appended
  have paid := Meter.covers read
  have bound : Host.Storage.cells l.program ≤ 2 * Meter.cells d.tree + 205 := by
    have low := (Configured.Absent.lowered_cells stage read).1
    have inc := ((Growth.install stage.install).trans (Growth.fresh recovery)).slots
    rw [blank,List.length_nil] at inc
    omega
  have count : l.program.members.val.length ≤ Meter.cells d.tree + 198 := by
    unfold allocationCount at paid
    have := extra.members
    omega
  refine ⟨?_,?_,bound,count⟩
  · unfold HostRules.nodeUnits
    unfold Host.Storage.cells at bound
    omega
  · have := extra.links
    omega

/-- Only the link estimate needs the additional parser width premise. -/
theorem source_sheet_space (input : Input t p) (_clean : issueFor p = none)
    (read : parser.parse t lexer.MAX_NOTICES .Native = .ok d)
    (width : (d.tree.bundles.val.map fun v => v.val.length).sum +
      (d.tree.links.val.map fun v => v.val.length).sum ≤ 67108864)
    (got : acquire t d .Native (Array.to_slice (Aeneas.Std.Array.empty prelude.Operation))
      ⟨1073741824#usize,none⟩ none = .ok l) :
    HostRules.nodeUnits l.program ≤ 33554432 ∧ HostRules.linkUnits l.program ≤ 134217728 ∧
    Host.Storage.cells l.program ≤ 268435456 ∧ l.program.members.val.length ≤ 268435456 := by
  obtain ⟨nodes,links,cells,members⟩ := acquired_bounds read (by rfl) got
  have price := Meter.narrow_cells read
  have short := input.length
  omega

end RustM4.Sheet.SourceSheetSpace
