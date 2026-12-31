import Proofs.M4.SourceScheduleRecord

/-! Copy the owners of the refused equations in a region. Each range
is priced independently. An unblocked unit contributes no initial
owners, so the subsequent scan can use its whole slot for new ones. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2 materialization.undecided

private def readable (s : signature.System) (xs : List signature.Key) : Prop :=
  ∀ k ∈ xs, k.val < s.equations.val.length

private theorem owners {it : Iter signature.Key} {xs : List signature.Key}
    {s : signature.System} {found : Vec graph.Instance}
    (tail : Rest it xs) (valid : readable s xs)
    (room : found.val.length + xs.length ≤ Usize.max) :
    ∃ ys, refused_loop0_loop0 it s found = .ok ys ∧
      ys.val.length = found.val.length + xs.length := by
  induction xs generalizing it found with
  | nil =>
    rw [refused_loop0_loop0,exhausted tail,bind_ok]
    exact ⟨_,rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨next,step,rest⟩ := more tail
    have low := valid k List.mem_cons_self
    have get : signature.System.equation s k = .ok s.equations.val[k.val] := by
      simp [signature.System.equation,fetch,List.getElem?_eq_getElem low]
    simp only [List.length_cons] at room
    obtain ⟨z,put,added⟩ := RustM2.push found s.equations.val[k.val].owner (by omega)
    have size : z.val.length = found.val.length + 1 := by simp [added]
    obtain ⟨ys,run,count⟩ :=
      ih (found := z) rest (fun i hit => valid i (.tail _ hit)) (by omega)
    rw [refused_loop0_loop0,step,bind_ok]
    simp only [uncurry_apply_pair,get,put,bind_ok,run,List.length_cons]
    exact ⟨_,rfl,by omega⟩

private def keys (c : signature.Selection) (i stop : Usize) :=
  ((c.refusals.val.drop i.val).take (stop.val - i.val)).flatMap (·.equations.val)

private theorem groups (c : signature.Selection) (i stop : Usize) (found : Vec graph.Instance)
    (read : readable c.system (keys c i stop))
    (room : found.val.length + (keys c i stop).length ≤ Usize.max) :
    ∃ ys, refused_loop0 c stop found i = .ok ys ∧
      ys.val.length = found.val.length + (keys c i stop).length := by
  rw [refused_loop0]
  by_cases lt : i < stop
  · have less : i.val < stop.val := lt
    have upper : stop.val ≤ Usize.max := by
      have := stop.hmax
      simp only [Usize.max,Usize.numBits] at this ⊢
      omega
    let j := core.num.Usize.saturating_add i 1#usize
    have advance : j.val = i.val + 1 :=
      RustM3.add_val _ _ (by simpa using Nat.lt_of_lt_of_le less upper)
    have dec : stop.val - j.val < stop.val - i.val := by rw [advance]; omega
    simp only [ite_eq_left lt,fetch,deref_val,bind_ok]
    by_cases inside : i.val < c.refusals.val.length
    · let g := c.refusals.val[i.val]
      have head : keys c i stop = g.equations.val ++ keys c j stop := by
        unfold keys
        rw [List.drop_eq_getElem_cons inside,
          show stop.val - i.val = stop.val - j.val + 1 by omega,List.take_succ_cons,
          List.flatMap_cons,advance]
      rw [head] at read room ⊢
      rw [List.length_append] at room ⊢
      have tail : Rest ⟨alloc.vec.Vec.deref g.equations,0⟩ g.equations.val := by simp [Rest]
      obtain ⟨z,put,sz⟩ := owners (found := found) (s := c.system) tail
        (fun k h => read k (List.mem_append_left _ h)) (by omega)
      obtain ⟨ys,go,endAt⟩ := groups c j stop z (fun k h => read k (List.mem_append_right _ h))
        (by omega)
      refine ⟨ys,?_,by omega⟩
      rw [List.getElem?_eq_getElem inside]
      simp only [core.slice.Slice.iter,lift,bind_ok]
      rw [put,bind_ok]
      exact go
    have same : keys c i stop = keys c j stop := by
      simp [keys,List.drop_eq_nil_of_le (Nat.le_of_not_gt inside),
        List.drop_eq_nil_of_le (show c.refusals.val.length ≤ j.val by omega)]
    rw [same] at read room ⊢
    rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    simp only [lift,bind_ok]
    exact groups c j stop found read room
  have high : stop.val ≤ i.val := Nat.le_of_not_gt lt
  exact ⟨found,by rw [ite_eq_right lt],by simp [keys,Nat.sub_eq_zero_of_le high]⟩
termination_by stop.val - i.val
decreasing_by all_goals exact dec

def refusal_keys (c : signature.Selection) (unit : Usize) : List signature.Key :=
  match c.ranges.val[unit.val]? with
  | some (some (_,i,stop)) => keys c i stop
  | _ => []

def Refusals (c : signature.Selection) (unit : Usize) : Prop :=
  (∀ k ∈ refusal_keys c unit, k.val < c.system.equations.val.length) ∧
  (refusal_keys c unit).length ≤ Usize.max

theorem refused_total {c : signature.Selection} {unit : Usize} (ok : Refusals c unit) :
    ∃ v, refused c unit = .ok v ∧ (Lifting.blocked c unit = false → v.val = []) := by
  have empty : refused_loop0 c 0#usize (alloc.vec.Vec.new _) 0#usize =
      .ok (alloc.vec.Vec.new _) := by rw [refused_loop0,ite_eq_right (lt_irrefl _)]
  unfold refused
  simp only [signature.Selection.range,fetch,deref_val,bind_ok,Lifting.blocked]
  cases hit : c.ranges.val[unit.val]? with
  | none => exact ⟨_,by simpa only [bind_ok,uncurry_apply_pair] using empty,fun _ => rfl⟩
  | some interval =>
    cases interval with
    | none => exact ⟨_,by simpa only [bind_ok,uncurry_apply_pair] using empty,fun _ => rfl⟩
    | some range =>
      obtain ⟨turn,i,stop⟩ := range
      have eq : refusal_keys c unit = keys c i stop := by simp [refusal_keys,hit]
      obtain ⟨read,room⟩ := ok
      rw [eq] at read room
      obtain ⟨v,run,count⟩ := groups c i stop (alloc.vec.Vec.new _) read (by simpa using room)
      refine ⟨v,?_,?_⟩
      · simpa only [bind_ok,uncurry_apply_pair] using run
      intro same
      have close : i = stop := by simpa using same
      apply List.eq_nil_of_length_eq_zero
      simpa [keys,close] using count

end RustM4.Configured.Schedule
