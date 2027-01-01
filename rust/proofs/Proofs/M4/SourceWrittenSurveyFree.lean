import Proofs.M4.SourceWrittenSurveyResult
import Proofs.M4.SourceLocatingLoaded
import Proofs.M4.SourceFreshBodies

/-! Names set aside for dots stay out of rows, operands, receivers and
comparison links. A call may have one of those names as its callee.
Generated projection arguments and outputs are fresh. -/

namespace RustM4.Configured.SourceWrittenSurvey.Apart

open Aeneas.Std katlang_kernel RustM2 Lowering SourceImage.Discovery

def Free (F : Nat → Prop) (cap : Nat) (x : graph.Node) := x.val < cap ∧ ¬F x.val

def Form (F : Nat → Prop) (cap i : Nat) : graph.Term → Prop
  | .Grace n _ _ => n.val < cap ∧ (F i ↔ F n.val)
  | .Read _ | .Block _ => True
  | .Select x _ | .Spread x _ | .Unary _ x | .Comparison x _ => ¬F i ∧ Free F cap x
  | .Binary _ x y => ¬F i ∧ Free F cap x ∧ Free F cap y
  | .Dot x _ _ _ y => ¬F i ∧ Free F cap x ∧ F y.val
  | _ => ¬F i

structure Safe (g : graph.Graph) (F : Nat → Prop) : Prop where
  low : ∀ i, F i → i < g.nodes.val.length
  nodes : ∀ i e, g.nodes.val[i]? = some e → Form F g.nodes.val.length i e.term
  rows : ∀ v ∈ g.rows.val, ∀ n ∈ v.val, Free F g.nodes.val.length n
  links : ∀ v ∈ g.links.val, ∀ l ∈ v.val, Free F g.nodes.val.length l.operand

variable {F H : Nat → Prop} {g h : graph.Graph} {i j cap size : Nat} {n : graph.Node}
  {term : graph.Term} {t : Slice U16}

theorem Free.later (x : Free F cap n) (le : cap ≤ size)
    (same : ∀ i, i < cap → (H i ↔ F i)) : Free H size n :=
  ⟨x.1.trans_le le,mt (same _ x.1).mp x.2⟩

theorem Form.later (x : Form F cap i term) (le : cap ≤ size)
    (same : ∀ i, i < cap → (H i ↔ F i)) (low : ∀ i, F i → i < cap) (here : i < cap) :
    Form H size i term := by
  have fresh : ¬F i → ¬H i := mt (same i here).mp
  cases term <;> simp only [Form] at x ⊢
  case Grace => exact ⟨x.1.trans_le le,(same i here).trans (x.2.trans (same _ x.1).symm)⟩
  case Binary => exact ⟨fresh x.1,x.2.1.later le same,x.2.2.later le same⟩
  case Dot => exact ⟨fresh x.1,x.2.1.later le same,(same _ (low _ x.2.2)).mpr x.2.2⟩
  all_goals first | exact fresh x | exact ⟨fresh x.1,x.2.later le same⟩

theorem Safe.same (ok : Safe g F) (nodes : h.nodes = g.nodes)
    (rows : h.rows = g.rows) (links : h.links = g.links) : Safe h F := by
  constructor <;> simp only [nodes,rows,links] <;>
    first | exact ok.low | exact ok.nodes | exact ok.rows | exact ok.links

theorem Safe.names (ok : Safe g F) (names : graph.Names) : Safe {g with names} F :=
  ok.same rfl rfl rfl

private theorem Safe.edit {i a back} (ok : Safe g F) (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : Safe (back x) F := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ok.same rfl rfl rfl

theorem Safe.slot {b k} (ok : Safe g F) (call : graph.Graph.slot g k = .ok (b,h)) : Safe h F := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.same rfl rfl rfl

private theorem Safe.declare {p m} (ok : Safe g F) (call : graph.Graph.declare g p = .ok (m,h)) :
    Safe h F := by
  unfold graph.Graph.declare at call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨u,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (ok.same (h := {g with members := v}) rfl rfl rfl).edit edit {a with properties := u}

private theorem Safe.expression (ok : Safe g F)
    (call : graph.Graph.expression g term none = .ok (n,h))
    (form : ∀ i, ¬F i → ∀ cap, Form F cap i term) :
    Safe h F ∧ Free F h.nodes.val.length n := by
  unfold graph.Graph.expression at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have update := Host.pushedAny push
  have high : g.nodes.val.length < v.val.length := by simp [update]
  have no : ¬F g.nodes.val.length := fun h => (Nat.lt_irrefl _ (ok.low _ h))
  refine ⟨⟨fun i a => (ok.low i a).trans high,?_,fun u hit x mem =>
    (ok.rows u hit x mem).later high.le (fun _ _ => Iff.rfl),fun u hit x mem =>
    (ok.links u hit x mem).later high.le (fun _ _ => Iff.rfl)⟩,high,no⟩
  intro i e hit
  change v.val[i]? = some e at hit
  rw [update] at hit
  by_cases before : i < g.nodes.val.length
  · rw [List.getElem?_append_left before] at hit
    exact (ok.nodes i e hit).later high.le (fun _ _ => Iff.rfl) ok.low before
  have low := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [List.length_append,List.length_singleton] at low
  obtain rfl : i = g.nodes.val.length := by omega
  simp at hit
  subst e
  exact form _ no _

private theorem Safe.single (ok : Safe g F) {n id}
    (call : graph.Graph.single g n = .ok (id,h)) (low : Free F g.nodes.val.length n) :
    Safe h F := by
  unfold graph.Graph.single at call
  obtain ⟨xs,one,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨ok.low,ok.nodes,?_,ok.links⟩
  intro w hit
  change w ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact ok.rows w hit
  simpa [Host.pushedAny one] using low

variable {r : lower.Region} {owner : graph.Instance} {src : graph.Property}

private theorem Safe.signature (ok : Safe g F) {v n}
    (call : graph.Graph.signature g v = .ok (n,h)) : Safe h F := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same rfl rfl rfl

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r t g ps = .ok (h,out))
    (ok : Safe g F) : Safe h F := by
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
    exact ih more call (ok.names names)

private theorem Safe.unpack (ok : Safe g F) {sigId ps}
    (call : lower.Region.unpack r ps t g = .ok (sigId,h)) : Safe h F := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((captures (rest_start _) read ok).signature first).signature call

/-- Each target replaces two default outputs with singleton rows. Only the
projection is published by the declaration at the end of the iteration. -/
private theorem projections {it : Cursor raw.Pattern} {xs sigId} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Safe g F) : Safe h F := by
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
    obtain ⟨read,node⟩ := ((ok.names names).slot helper).expression value (fun _ _ _ => trivial)
    have first := read.single bundle node
    have boundHelper := first.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
    have next := boundHelper.slot projection
    obtain ⟨operand,index⟩ := (next.expression callee (fun _ _ _ => trivial)).1.expression arg (fun _ _ _ => trivial)
    obtain ⟨result,fresh⟩ := (operand.single args index).expression invoke (fun _ no _ => no)
    have second := result.single singleton fresh
    have projected := second.edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (projected.declare stored)

private theorem Safe.assignment (ok : Safe g F) {v}
    (call : lower.Region.assignment r owner src v t g = .ok h) : Safe h F := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call (ok.unpack first)

variable {tree : raw.Tree}

private theorem branches {it : Iter raw.Clause} {xs family} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g family = .ok h)
    (ok : Safe g F) : Safe h F := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons c tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := ok.edit branch {a with kind := .Branch}
    exact ih more call (first.edit group {b with arms})

private theorem family {cs} (call : lower.Region.family r owner cs t g = .ok h)
    (ok : Safe g F) : Safe h F := by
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
      have put := ok.edit edit {a with kind := .Written, parameters, arms}
      exact (put.names names).declare stored
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,group,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have made := branches (rest_start _) group (ok.slot slot)
    exact (made.names names).declare stored

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner t tree g = .ok h)
    (ok : Safe g F) : Safe h F := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih more call ((ok.names names).declare stored)
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := (ok.names names).edit edit {a with assignment := some (.Holder row)}
      exact ih more call ((hold.declare stored).assignment enter)
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        exact ih more call (family group ok)

theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r t tree it g = .ok h)
    (ok : Safe g F) : Safe h F := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (members (iterates s.declarations) step ok)

end RustM4.Configured.SourceWrittenSurvey.Apart
