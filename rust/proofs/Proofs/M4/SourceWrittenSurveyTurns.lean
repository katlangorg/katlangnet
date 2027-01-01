import Proofs.M4.SourceWrittenSurveyGrowth

/-! Follow the gate table through the units of signature selection. The
existing unit invariant supplies the conditions of each production turn.
A turn extends the pattern arena and keeps the cache that its survey
left. -/

namespace RustM4.Configured.SourceWrittenSurvey.Gates

open SourceSelecting
open scoped SourceFinalSurvey
open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T M N P a b A B C n : Nat} {own : List graph.Instance}
  {c d e : signature.Selection} {m u v : budget.Meter} {r q : signature.rounds.Reading} {ks : List Key}

open Lean Elab Term Meta in
/-- As with `survey_step%`, use the existing lemmas of the selecting
pass. These are one level deeper, inside its loop proof. -/
local elab "turn% " part:ident : term => do
  let some proof := (← getConstInfo ``SourceSelecting.source_selected).value? true
    | throwError "expected the selection proof"
  let #[loop] := proof.getUsedConstants.filter (fun n => isPrivateName n &&
      n.getPrefix ++ `turns_runs == n) | throwError "expected the selection loop"
  let some body := (← getConstInfo loop).value? true | throwError "expected the loop proof"
  let #[decl] := body.getUsedConstants.filter (fun n => isPrivateName n &&
      n.getPrefix ++ part.getId == n) | throwError "expected one {part} in the loop"
  mkConstWithFreshMVarLevels decl

private abbrev Stage := (turn% Going)

private theorem turns (p : Planted g s t R W) (units : Units s c.system own)
    (ids : ks = c.system.units.val.flatMap fun v => v.val) (known : Usize) (order : alloc.vec.Vec Usize) :
    ∀ (is : List Usize) (j : Usize) (d : signature.Selection) (h : graph.Graph) (u : budget.Meter)
      (r : signature.rounds.Reading) (A B C : Nat), order.val.drop j.val = is →
      (∀ i ∈ is, i.val < c.system.units.val.length) → Stage g s f t R W M N P ks c m A B C d h u r →
      d.interrupted = none → A + 4 * cost W c.system is ≤ Usize.max → 4 * (B + 4 * cost W c.system is) + 1 ≤ Usize.max →
      C + 2 * width c.system is ≤ Usize.max →
      ∀ e k v q, signature.select.Selection.select_loop1 d h s f t u known r order j = .ok (e,k,v,q) →
        v.failure = none → u.failure = none ∧ (Valid h s d.gates → Valid k s e.gates) := by
  intro is
  induction is with
  | nil =>
    intro j d h u r A B C rest _ _ _ _ _ _ e k v q run paid
    have out : order.val[j.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    rw [signature.select.Selection.select_loop1.eq_def] at run
    simp only [deref_val,fetch,out,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨paid,id⟩
  | cons i is ih =>
    intro j d h u r A B C rest stored x idle fit space few e k v q run final
    obtain ⟨live,adds,_,good,filed,chose,_,bounded,_,_,guarded⟩ := show Stage .. from x
    have at_j : order.val[j.val]? = some i := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : j.val < order.val.length := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less order.property
    have inside := stored i (by simp)
    obtain ⟨set,unit⟩ : ∃ v, c.system.units.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem inside⟩
    have mem := List.mem_of_getElem? unit
    have same : d.system.units = c.system.units := by rw [chose.1]
    have count := chose.count
    have paid : cost W c.system (i::is) = (set.val.map fun k => W (home c.system k)).sum + cost W c.system is := by
      simp [SourceSelecting.cost,unit]
    have wide : width c.system (i::is) = set.val.length + width c.system is := by simp [SourceSelecting.width,unit]
    rw [paid] at fit space
    rw [wide] at few
    have part := units.part mem
    rw [signature.select.Selection.select_loop1.eq_def] at run
    simp only [deref_val,fetch,at_j,bind_ok,same,unit] at run
    obtain ⟨keys,copy,run⟩ := returned run
    obtain ⟨_,again,eq⟩ := finishes (SourceSelecting.copy_runs (alloc.vec.Vec.deref set))
    cases Result.ok_injective (again.symm.trans copy)
    have eq : (alloc.vec.Vec.deref keys).val = set.val := by rw [deref_val,eq,deref_val]
    have low : ∀ k ∈ (alloc.vec.Vec.deref keys).val, k ∈ ks ∧ k.val < d.system.equations.val.length := by
      intro k hk
      rw [eq] at hk
      exact ⟨ids ▸ List.mem_flatMap.mpr ⟨set,mem,hk⟩,by rw [count]; exact part.low k hk⟩
    have sum : (((alloc.vec.Vec.deref keys).val.map (home d.system)).map W).sum =
        (set.val.map fun k => W (home c.system k)).sum := by
      rw [eq,List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      change W (home d.system k) = _
      rw [home_kept chose.2]
    generalize (set.val.map fun k => W (home c.system k)).sum = z at sum fit space
    obtain ⟨⟨d1,u1⟩,survey,passed⟩ := finishes (survey_runs (keys := alloc.vec.Vec.deref keys) live.world
      (shelf_lists live.shelf) (planted_adds adds p) (homes_owned fun k hk => (low k hk).2) good filed bounded
      (by rw [sum]; omega)
      (by rw [sum]; omega) u)
    have room := passed.room
    rw [sum] at room
    have watched := survey_sound guarded (alloc.vec.Vec.deref keys) u _ survey
    have x1 := (turn% near) x (a := A + 4 * z)
      (b := B + 4 * z) passed.near passed.good passed.filed passed.later room (by omega) watched
    have idle1 : d1.interrupted = none := by rw [passed.near.1]; exact idle
    have size1 : d1.system.equations.val.length = d.system.equations.val.length := by
      simpa using congrArg List.length passed.near.2
    rw [survey] at run
    simp only [bind_ok,uncurry_apply_pair] at run
    obtain ⟨live1,_,_,good1,filed1,_,_,_,_,_,watched1⟩ := show Stage .. from x1
    have borders : (if i != 0#usize then signature.select.Selection.boundaries d1 s (alloc.vec.Vec.deref keys) i
        else if known != 0#usize then signature.select.Selection.boundaries d1 s (alloc.vec.Vec.deref keys) i
        else Result.ok d1) ⦃ e => Bordered h d1.system.equations.val.length ks d1 e ⦄ := by
      have run := boundaries_runs (ks := ks) live1.world good1 (keys := alloc.vec.Vec.deref keys)
        (fun k hk => by rw [size1]; exact low k hk) watched1.guided i
      split
      · exact run
      · split
        · exact run
        · exact returns rfl ⟨good1,.refl d1,rfl,rfl,rfl,le_refl _,watched1.guided⟩
    obtain ⟨d2,border,bordered⟩ := finishes borders
    rw [border,bind_ok] at run
    have x2 := (turn% near) x1 (a := A + 4 * z)
      (b := B + 4 * z) bordered.near bordered.good
      (fun i v read => filed1 i v (by rw [←bordered.rows]; exact read)) (.refl u1)
      ⟨by rw [bordered.gates]; exact room.gates,bordered.reads.trans room.reads⟩ (by omega)
      ⟨by rw [bordered.near.1]; exact watched1.wired,bordered.guided⟩
    have idle2 : d2.interrupted = none := by rw [bordered.near.1]; exact idle1
    obtain ⟨live2,_,_,_,_,chose2,_,_,few2,_,_⟩ := show Stage .. from x2
    have size2 : d2.system.equations.val.length = c.system.equations.val.length := chose2.count
    have width' : (alloc.vec.Vec.deref keys).val.length = set.val.length := congrArg List.length eq

    obtain ⟨⟨d3,h3,q3,u3⟩,unitCall,turned⟩ := finishes (unit_runs live2 (keys := alloc.vec.Vec.deref keys)
      ⟨by rw [eq]; exact part.once,fun k hk => by rw [size2,←count]; exact (low k hk).2⟩
      (by rw [width']; omega))
    rw [width'] at turned
    have x3 := (turn% turn) x2 turned
    have idle3 : d3.interrupted = none := by rw [turned.frame]; exact idle2
    obtain ⟨⟨go,d4⟩,record,frame,clean,_⟩ := finishes
      ((turn% record_turn_runs) d3 i j (alloc.vec.Vec.len d.refusals) u3.failure idle3)
    obtain ⟨_,_,_,good3,_⟩ := show Stage .. from x3
    have x4 := (turn% marked) x3 (e := d4) (by rw [frame]) (by rw [frame]) (by rw [frame]; exact good3.answers)
    have through : u3.failure = none → u.failure = none ∧ (Valid h s d.gates → Valid h3 s d4.gates) := by
      intro done
      have clear := turned.solved.later.clean done
      have flow : Flow h s d u d1 u1 := Gates.survey _ _ _ _ _ _ _ _ survey
      obtain ⟨prior,carry⟩ := flow clear
      refine ⟨prior,?_⟩
      have kept : d4.gates = d1.gates := by rw [frame,turned.frame]; exact bordered.gates
      rw [kept]
      exact fun gates => (carry gates).after turned.solved.adds.patterns
    simp only [unitCall,record,bind_ok,uncurry_apply_pair] at run
    cases go with
    | true =>
      simp only [ite_true,lift,bind_ok] at run
      obtain ⟨paid3,last⟩ := ih (core.num.Usize.saturating_add j 1#usize) d4 h3 u3 q3 _ _ _
        (by rw [next,←List.tail_drop,rest]; rfl) (fun i h => stored i (by simp [h])) x4 (clean rfl)
        (by omega) (by omega) (by omega) e k v q run final
      exact ⟨(through paid3).1,last ∘ (through paid3).2⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      split at run
      · rename_i fail
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        simp [core.option.Option.is_some,final] at fail
      · cases Result.ok_injective run
        exact through final

private theorem selected (begun : Begun g s f t R W D T M N P a b own c m) (valid : Valid g s c.gates) :
    signature.select.Selection.select c g s f t m ⦃ d h u => u.failure = none → Valid h s d.gates ⦄ := by
  have room := begun.room
  have space := begun.space.keys
  have units := begun.units
  unfold signature.select.Selection.select
  simp only [lift,bind_ok]
  step with scale_runs as ⟨n⟩
  step with allocate_runs as ⟨paid,u,later,_,unpaid⟩
  cases paid with
  | false =>
    exact returns rfl (fun _ => valid)
  | true =>
    simp only [ite_true]
    step with reading_new_runs (g := g) (y := c.system) as ⟨r,cells⟩
    simp only [core.slice.Slice.iter,bind_ok]
    have ranges := (survey_step% SourceSelecting.source_selected ranges_runs)
      c.system.units.val ⟨alloc.vec.Vec.deref c.system.units,0⟩ c.ranges
      (by simpa using rest_start (alloc.vec.Vec.deref c.system.units))
      (by rw [begun.ranges]; have := c.system.units.property; simp)
    obtain ⟨v,ran,_⟩ := finishes ranges
    rw [ran,bind_ok]
    step with order_runs begun.furnished begun.world.levels begun.steps begun.first as ⟨order,once,low⟩
    have most := units.cost_le (W := W) once low
    have wide := units.width_le once low
    have gates := begun.gates
    have reads := begun.reads
    have start : Stage g s f t R W M N P (c.system.units.val.flatMap fun v => v.val) c m a b 0
        {c with ranges := v} g u r := by
      refine (survey_step% SourceSelecting.source_selected mk)
        ⟨begun.world,begun.good.system,begun.space,begun.shelf,cap_later begun.cap later,cells⟩
        (.refl g) later ⟨begun.good.system,begun.good.answers,begun.good.gates⟩
        begun.filed ⟨rfl,rfl⟩ rfl ⟨room.gates,room.reads⟩ ?_ ?_ ?_
      · change c.refusals.val.length ≤ 0
        rw [begun.refusals]
        simp
      · change ∀ x ∈ c.refusals.val, _
        rw [begun.refusals]
        simp
      · refine ⟨fun k mem => begun.good.system.known _ mem,fun k hk e read r mem => ?_⟩
        obtain ⟨v,one,two⟩ := List.mem_flatMap.mp hk
        rw [begun.fresh v one k two e read] at mem
        cases mem
    obtain ⟨⟨d,h,u',q⟩,run,_⟩ := finishes
      ((survey_step% SourceSelecting.source_selected turns_runs) begun.planted units rfl c.system.earlier order
        order.val 0#usize _ g u r a b 0 (by simp)
        (fun i mem => by have := low i mem; have := units.count; omega) start begun.idle.2
        (by omega) (by omega) (by omega))
    have valid' := turns begun.planted units rfl c.system.earlier order order.val 0#usize _ g u r a b 0
      (by simp) (fun i mem => by have := low i mem; have := units.count; omega) start begun.idle.2
      (by omega) (by omega) (by omega) _ _ _ _ run
    rw [run,bind_ok]
    exact returns rfl (fun clean => (valid' clean).2 valid)

theorem picked (begun : Begun g s f t R W D T M N P 0 b own c m)
    (call : signature.select.Selection.select c g s f t m = .ok (d,h,u)) (paid : u.failure = none) :
    Valid h s d.gates := by
  have start : Valid g s c.gates := by
    refine ⟨begun.good.gates,?_⟩
    rintro i j b ⟨k,_,_,_,_,hit⟩
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have := begun.room.gates
    omega
  obtain ⟨_,actual,next⟩ := finishes (selected begun start)
  cases Result.ok_injective (actual.symm.trans call)
  exact next paid

end RustM4.Configured.SourceWrittenSurvey.Gates
