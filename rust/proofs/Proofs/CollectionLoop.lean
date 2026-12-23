import Proofs.Reads

/-! A lockstep induction on the live collector traversal and the extracted collecting loop. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

abbrev RustAnswer := Aeneas.Std.Result
  (Aeneas.Std.core.result.Result evaluation.Value evaluation.Fault × evaluation.State)

/-- The live collector is a List.mapM over addresses. Use its actual
accumulator so the induction also checks left-to-right item order. -/
def liveLoop (xs : List Slot) (items : Vec evaluation.Item) :=
  List.mapM.loop (fun a => Prod.fst <$> demandNeedRecursive a)
    (xs.map Slot.address) (items.val.map item).reverse

def CollectorRun (w : Invocation) (xs : List Slot) (r : evaluation.State) (s : EvalState)
    (items : Vec evaluation.Item) (m : RustAnswer) : Prop :=
  ∃ (r' : evaluation.State) (t : EvalState),
    r'.events.val = r.events.val ++ visits .Demand w.zero (wants xs) ∧
    Coherent w r'.publication t ∧
    completed t = completed s ++ (attempted w.zero (wants xs)).map w.operand ∧
    (∀ i c, (∀ p ∈ xs, p.address < i) → s.needs[i]? = some c → t.needs[i]? = some c) ∧
    match firstBad w.zero (wants xs) with
    | some bad => ∃ a, m = .ok (.Err (.Arity a),r') ∧
        Blame w bad.expression.span 0 .Nested a ∧
        (liveLoop xs items).runState s = (.error w.innerFailure,t)
    | none => ∃ out, m = .ok (.Ok (.List out),r') ∧
        (liveLoop xs items).runState s = (.ok (out.val.map item),t)

variable {w : Invocation} {s t : EvalState} {r : evaluation.State} {p : Slot} {xs : List Slot}
    {x : evaluation.Item} {items moreItems : Vec evaluation.Item}

theorem loop_one (h : (demandNeedRecursive p.address).runState s = (.ok (counted (item x)),t))
    (pushed : moreItems.val = items.val ++ [x]) (xs : List Slot) :
    (liveLoop (p::xs) items).runState s = (liveLoop xs moreItems).runState t := by
  rw [liveLoop,List.map_cons,List.mapM.loop,bind_value (map_ok Prod.fst h),liveLoop,pushed]
  simp

theorem loop_bad (h : (demandNeedRecursive p.address).runState s = (.error w.innerFailure,t))
    (items : Vec evaluation.Item) (xs : List Slot) :
    (liveLoop (p::xs) items).runState s = (.error w.innerFailure,t) := by
  rw [liveLoop,List.map_cons,List.mapM.loop]
  exact bind_failure (map_error Prod.fst h) _

theorem collect_loop (xs : List Slot) (it : Iter evaluation.Cell) (items : Vec evaluation.Item)
    (rest : Rest it (xs.map Slot.cell)) (supplied : Available w s xs)
    (start : Coherent w r.publication s)
    (bound : r.events.val.length + 2 * xs.length ≤ Aeneas.Std.Usize.max)
    (capacity : items.val.length + xs.length ≤ Aeneas.Std.Usize.max) :
    CollectorRun w xs r s items (evaluation.collect_loop it w.head r items) := by
  induction xs generalizing it items r s with
  | nil =>
    refine ⟨r,s,by simp [wants],start,by simp [wants],fun _ _ _ h => h,?_⟩
    rw [evaluation.collect_loop,exhausted rest]
    simp only [wants,List.map_nil,List.filter_nil,none_bad]
    refine ⟨items,by simp,?_⟩
    rw [liveLoop,List.map_nil,List.mapM.loop,List.reverse_reverse]
    rfl
  | cons p xs ih =>
    rw [List.map_cons] at rest
    obtain ⟨j,step,hj⟩ := more rest
    rw [List.length_cons] at bound capacity
    have stored := supplied.cells _ (.head _)
    have quiet := supplied.quiet _ (.head _)
    by_cases ok : w.canRead p
    · obtain ⟨r',t,x,run,live,post,ev,tracks⟩ := read_one stored quiet start (by omega) ok
      obtain ⟨vs,pushed,add⟩ := push items x (by omega)
      have lim := visits_length .Demand w.zero (wants [p])
      have singleBound : (wants [p]).length ≤ 1 := List.length_filter_le _ _
      obtain ⟨r'',u,ev',finalState,trace,keep,tail⟩ :=
        ih j vs hj (supplied.tail tracks) post
          (by rw [ev,List.length_append]; omega)
          (by simp [add]; omega)
      obtain ⟨first,_,events,attempts⟩ := read_next p xs ok
      refine ⟨r'',u,by rw [ev',ev,events,List.append_assoc],finalState,?_,?_,?_⟩
      · rw [trace,tracks.completions,attempts,List.map_append,List.append_assoc]
      · intro i c later get
        exact keep i c (fun _ m => later _ (.tail _ m)) (tracks.later (later p (.head _)) get)
      · rw [first,evaluation.collect_loop,step,loop_one live add xs]
        simpa [run,pushed] using tail
    · obtain ⟨r',t,e,run,live,post,ev,tracks,blame⟩ := read_bad stored quiet start (by omega) ok
      obtain ⟨first,events,attempts⟩ := read_here p xs ok
      refine ⟨r',t,by rw [ev,events],post,?_,?_,?_⟩
      · rw [attempts,tracks.completions]; rfl
      · exact fun _ _ later get => tracks.later (later _ (.head _)) get
      · rw [first,evaluation.collect_loop,step]
        exact ⟨e,by simp [run],blame,loop_bad live _ _⟩

end Execution.Invocation
end RustM2
