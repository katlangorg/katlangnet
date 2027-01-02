import Proofs.M4.SourceClauseArrivalRetained

/-! Charge the physical growth from the declaration loop separately
from the widths of the input rows. A new slot costs one and a singleton
row costs two, allowing a visit through its holder as well. -/

namespace RustM4.Configured.SourceClauseArrival.Declarations

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h u : graph.Graph} {i j : graph.Instance} {r : lower.Region}
  {t : Slice U16} {m n : Nat}

def storage (g : graph.Graph) := g.bodies.val.length + g.nodes.val.length +
  g.members.val.length + 2 * (g.rows.val.map (·.val.length)).sum

structure Added (g h : graph.Graph) (n : Nat) : Prop where
  rows : g.rows.val <+: h.rows.val
  paid : storage h ≤ storage g + n

private theorem Added.trans (a : Added g h m) (b : Added h u n) : Added g u (m+n) :=
  ⟨a.rows.trans b.rows,by have := a.paid; have := b.paid; omega⟩

private theorem Added.raise (a : Added g h m) (le : m ≤ n) : Added g h n :=
  ⟨a.rows,a.paid.trans (Nat.add_le_add_left le _)⟩

private theorem Added.refl (g) : Added g g 0 := ⟨List.prefix_refl _,le_rfl⟩

private theorem Added.names (g : graph.Graph) (names) : Added g {g with names} 0 :=
  ⟨List.prefix_refl _,le_rfl⟩

private theorem slot {k} (run : graph.Graph.slot g k = .ok (i,h)) : Added g h 1 := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨List.prefix_refl _,by simp [storage,Host.pushedAny push]; omega⟩

private theorem edited {a back} (run : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : Added g (back x) 0 := by
  rw [(SourceImage.PropertyOwners.slotOf run).2]
  exact ⟨List.prefix_refl _,by simp [storage,put,RustM3.write_val]⟩

private theorem declared {q id} (run : graph.Graph.declare g q = .ok (id,h)) :
    Added g h 1 := by
  rw [graph.Graph.declare] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,atId,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [(SourceImage.PropertyOwners.slotOf atId).2]
  exact ⟨List.prefix_refl _,by simp [storage,put,RustM3.write_val,Host.pushedAny push]; omega⟩

private theorem expression {e site id} (run : graph.Graph.expression g e site = .ok (id,h)) :
    Added g h 1 := by
  rw [graph.Graph.expression] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨List.prefix_refl _,by simp [storage,Host.pushedAny push]; omega⟩

private theorem singleton {x id} (run : graph.Graph.single g x = .ok (id,h)) :
    Added g h 2 := by
  rw [graph.Graph.single] at run
  obtain ⟨_,one,run⟩ := returned run
  rw [graph.Graph.bundle] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨⟨_,(Host.pushedAny push).symm⟩,by
    simp [storage,Host.pushedAny push,Host.pushedAny one]; omega⟩

variable {owner : graph.Instance} {src : graph.Property} {sigId : graph.Patterns}

private theorem signature {ps id} (run : graph.Graph.signature g ps = .ok (id,h)) :
    Added g h 0 := by
  obtain ⟨_,same,_⟩ := Host.Shape.signed run
  rw [same]
  exact ⟨List.prefix_refl _,le_rfl⟩

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (run : lower.Region.unpack_loop it r t g ps = .ok (h,out)) :
    Added g h 0 := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .refl _
  | cons p xs ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at run
    cases p <;> try solve | simp at run
    obtain ⟨⟨_,names⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact (Added.names g names).trans (ih tail run)

private theorem unpack {ps} (run : lower.Region.unpack r ps t g = .ok (sigId,h)) :
    Added g h 0 := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at run
  obtain ⟨⟨_,_⟩,copy,run⟩ := returned run
  obtain ⟨⟨_,_⟩,inner,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact ((captures (rest_start _) copy).trans (signature inner)).trans (signature run)

/-- Each target contributes four expressions, three singleton rows (helper
output, call arguments, wrapper output) and one member for the wrapper. -/
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (run : lower.Region.assignment_loop it r owner src t g sigId = .ok h) :
    Added g h (13 * xs.length) := by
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
    have step : Added g _ 13 := ((start.trans body).trans call).trans result
    rw [List.length_cons] at bound
    exact (step.trans (ih tail (by omega) run)).raise (by simp; omega)

/-- The caller separately charges the holder member. The two signatures and
thirteen positions per target fit in the remaining assignment budget. -/
private theorem assignment {v : Slice raw.Pattern}
    (run : lower.Region.assignment r owner src v t g = .ok h) :
    Added g h (0 + 13 * v.val.length) := by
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
    Added g h 2 := by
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
      exact ((edited edit _).trans ((Added.names _ names).trans (declared store))).raise (by decide)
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
    Added g h (2 * demand tree ds) := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact .refl _
  | cons q ds ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at run
    rw [demand,List.map_cons,List.sum_cons,Nat.mul_add]
    cases q with
    | Property =>
      obtain ⟨⟨_,names⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,store,run⟩ := returned run
      exact (((Added.names g names).trans (declared store)).raise (by simp [cost])).trans (ih tail run)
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

theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (run : declareAt r t tree it g = .ok h) : Added g h (2 * total tree ss) := by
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
    rw [total,List.map_cons,List.sum_cons,Nat.mul_add]
    exact (members (iterates s.declarations) step).trans (ih (it := j) tail (by omega) run)

end RustM4.Configured.SourceClauseArrival.Declarations
