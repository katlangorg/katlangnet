import Proofs.M4.SourceSelectingDeclaring
import Proofs.M4.ReopenSelection

/-! The tables of a selection grow to the program, the operation pays, and the
answers and plans get a place for each equation. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {W : graph.Instance → Nat} {y z : signature.System} {c : signature.Selection} {L N a b : Nat}

/-- The selection `c` after its tables have grown to the program. -/
structure Opened (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (W : graph.Instance → Nat)
    (c d : signature.Selection) : Prop where
  fit : Fit g d.system
  sole : Inferring g d.system
  filed : Filed g t R W d.system
  equations : d.system.equations = c.system.equations
  earlier : d.system.earlier.val = c.system.equations.val.length
  conflicts : d.system.conflicts = c.system.conflicts
  units : d.system.units.val = []
  plans : d.plans = c.plans
  answers : d.answers = c.answers
  gates : d.gates = c.gates
  refusals : d.refusals.val = []
  ranges : d.ranges.val = []
  idle : d.finished = false ∧ d.interrupted = none

private theorem seeded {a : graph.Algorithm} {x : signature.Target} (eq : Lifting.initialSignature a = .Known x) :
    x = .External a.parameters := by
  unfold Lifting.initialSignature at eq
  cases kind : a.kind <;> rw [kind] at eq <;> cases eq
  rfl

private theorem len_eq {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by simp

theorem reopen_runs (rest : Rested g t R W c a b) (firm : Firm g) :
    signature.Selection.reopen c g ⦃ d => Opened g t R W c d ⦄ := by
  have avail : Lifting.CanReopen g c := ⟨rest.uses,rest.signatures,rest.rows⟩
  obtain ⟨d,run,image⟩ := Lifting.reopen avail
  obtain ⟨uses,signatures,rows⟩ := image.sizes avail
  have known : ∀ x, signature.Signature.Known x ∈ d.system.signatures.val →
      Aimed g d.system.equations.val.length x := by
    intro x mem
    rw [image.heads] at mem
    rcases List.mem_append.mp mem with old | new
    · rw [image.equations]; exact rest.known x old
    · obtain ⟨a,here,eq⟩ := List.mem_map.mp new
      rw [seeded eq]
      exact (firm a (List.mem_of_mem_drop here)).2.2.1
  have callees : ∀ u ∈ d.system.uses.val, ∀ i, u.callee = some i → i.val < g.bodies.val.length := by
    intro u mem i eq
    rw [image.uses] at mem
    rcases List.mem_append.mp mem with old | new
    · exact rest.callees u old i eq
    · rw [List.eq_of_mem_replicate new] at eq; cases eq
  have sole : Inferring g d.system := by
    intro i ⟨k,key⟩
    rw [image.heads] at key
    by_cases low : i.val < c.system.signatures.val.length
    · rw [List.getElem?_append_left low] at key
      exact rest.sole i ⟨k,key⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at key
      obtain ⟨a,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? key)
      cases seeded eq
  have filed : Filed g t R W d.system := by
    intro i v read
    rw [image.rows] at read
    by_cases low : i.val < c.system.rows.val.length
    · rw [List.getElem?_append_left low] at read
      exact rest.filed i v read
    · rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at read
      rw [List.eq_of_mem_replicate (List.mem_of_getElem? read)]
      exact ⟨fun n mem => by simp at mem,by simp⟩
  refine returns run ⟨⟨uses,signatures,rows,known,callees,?_,?_⟩,sole,filed,image.equations,?_,?_,?_,?_,?_,?_,
    image.refusals,?_,image.finished,image.interrupted⟩
  · rw [image.equations]; exact rest.owners
  · rw [image.equations]; exact rest.reads
  · rw [image.earlier]; simp
  all_goals
    clear image uses signatures rows known callees sole filed
    unfold signature.Selection.reopen signature.System.reopen at run
    obtain ⟨e,inner,run⟩ := returned run
    obtain ⟨⟨v,v1⟩,_,inner⟩ := returned inner
    simp only [uncurry_apply_pair] at inner
    obtain ⟨⟨v2,v3⟩,_,inner⟩ := returned inner
    simp only [uncurry_apply_pair] at inner
    obtain ⟨x,_,run⟩ := returned run
    cases Result.ok_injective inner
    cases Result.ok_injective run
    rfl

private theorem fresh_loop_runs (stored : ∀ i ∈ s.order.val, i.val < s.levels.val.length) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (n : Usize), Rest it xs → (∀ i ∈ xs, i ∈ s.order.val) →
      scope.Scopes.fresh_loop it s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties s.captures
        s.inferred s.excluded s.indexed s.module_reads n ⦃ _n => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it n rest _
    rw [scope.Scopes.fresh_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons i xs ih =>
    intro it n rest inside
    obtain ⟨j,next,tail⟩ := more rest
    have read := List.getElem?_eq_getElem (stored i (inside i (by simp)))
    have level : scope.Scopes.level s i ⦃ _l => True ⦄ := returns ((SourceScheduledTables.level_iff _).mpr read) trivial
    rw [scope.Scopes.fresh_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with level as ⟨l⟩
    simp only [lift,bind_ok]
    exact ih j _ tail fun x mem => inside x (by simp [mem])

/-- **The payment and the registration.** Without the payment nothing changes. -/
theorem analyze_runs (w : World g s f t R) (firm : Firm g) (counted : Counted g) (fit : Fit g y)
    (sole : Inferring g y) (shelf : Shelf g L N) (b : Branching s) (blank : y.units.val = [])
    (regions : s.regions.val.length + 1 ≤ Usize.max)
    (equations : y.equations.val.length + s.order.val.length ≤ Usize.max)
    (patterns : g.patterns.val.length + s.order.val.length ≤ Usize.max)
    (conflicts : y.conflicts.val.length + s.order.val.length ≤ Usize.max) (m : budget.Meter) :
    signature.equations.System.analyze y g s f m ⦃ z h u => Later m u ∧
      (u.failure = none → Opening g s y L N z h) ∧ (u.failure ≠ none → h = g ∧ z = y) ⦄ := by
  unfold signature.equations.System.analyze scope.Scopes.fresh
  simp only [core.slice.Slice.iter,bind_ok]
  step with fresh_loop_runs b.stored s.order.val _ 0#usize (by simpa using rest_start (alloc.vec.Vec.deref s.order))
    (fun _ mem => mem) as ⟨n⟩
  step with spend_runs m n as ⟨paid,u,later,yes,no⟩
  cases paid with
  | false => exact returns (x := (y,g,u)) rfl ⟨later,fun clean => absurd clean (no rfl),fun _ => ⟨rfl,rfl⟩⟩
  | true =>
    simp only [ite_true]
    step with allocate_runs u n as ⟨paid,v,later',yes',no'⟩
    cases paid with
    | false =>
      exact returns (x := (y,g,v)) rfl
        ⟨later.trans later',fun clean => absurd clean (no' rfl),fun _ => ⟨rfl,rfl⟩⟩
    | true =>
      simp only [ite_true]
      step with declare_runs w firm counted fit sole shelf b blank regions equations patterns conflicts as ⟨z,h,opening⟩
      exact ⟨later.trans later',fun _ => opening,fun bad => absurd (yes' rfl).1 bad⟩

private theorem prepare_loop0_runs : ∀ (n : Nat) (d : signature.Selection),
    d.system.equations.val.length - d.answers.val.length = n → d.answers.val.length ≤ d.system.equations.val.length →
      signature.Selection.prepare_loop0 d ⦃ r => ∃ v : alloc.vec.Vec (Option signature.Answer),
        r = (d.finished,d.system.units,d.system.equations,d.system.earlier,d.system.uses,d.system.signatures,
          d.system.conflicts,d.system.order,d.system.rows,d.plans,d.forms,d.bundles,d.gates,d.cycles,v,d.refusals,
          d.ranges,d.rounds,d.classifications,d.interrupted) ∧ v.val = d.answers.val ++ List.replicate n none ⦄ := by
  intro n
  induction n with
  | zero =>
    intro d gap _
    rw [signature.Selection.prepare_loop0.eq_def]
    have stop : ¬ alloc.vec.Vec.len d.answers < alloc.vec.Vec.len d.system.equations := by
      simp only [UScalar.lt_equiv,len_eq]; omega
    simp only [stop,ite_false]
    exact returns rfl ⟨d.answers,rfl,by simp⟩
  | succ n ih =>
    intro d gap less
    have small := d.system.equations.property
    rw [signature.Selection.prepare_loop0.eq_def]
    have go : alloc.vec.Vec.len d.answers < alloc.vec.Vec.len d.system.equations := by
      simp only [UScalar.lt_equiv,len_eq]; omega
    simp only [go,ite_true]
    obtain ⟨v,push,grown⟩ := RustM2.push d.answers none (by omega)
    rw [push,bind_ok]
    have size : v.val.length = d.answers.val.length + 1 := by rw [grown]; simp
    refine WP.spec_mono (ih {d with answers := v} (show d.system.equations.val.length - v.val.length = n by omega)
      (show v.val.length ≤ d.system.equations.val.length by omega)) ?_
    rintro r ⟨u,eq,all⟩
    refine ⟨u,eq,?_⟩
    rw [all,grown,List.append_assoc,List.replicate_succ]
    rfl

private theorem prepare_loop1_runs (y : signature.System) (low : y.earlier.val ≤ y.equations.val.length) :
    ∀ (n : Nat) (v : alloc.vec.Vec signature.seal.Plan), y.earlier.val - v.val.length = n →
      signature.Selection.prepare_loop1 y.units y.equations y.earlier y.uses y.signatures y.conflicts y.order y.rows v
        ⦃ w => ∀ x ∈ w.val, x ∈ v.val ∨ ∃ e ∈ y.equations.val, x.own = e.own ∧ x.parameters = e.own ⦄ := by
  intro n
  induction n with
  | zero =>
    intro v gap
    rw [signature.Selection.prepare_loop1.eq_def]
    have stop : ¬ alloc.vec.Vec.len v < y.earlier := by
      simp only [UScalar.lt_equiv,len_eq]; omega
    simp only [stop,ite_false]
    exact returns rfl fun x mem => .inl mem
  | succ n ih =>
    intro v gap
    have small := y.equations.property
    rw [signature.Selection.prepare_loop1.eq_def]
    have go : alloc.vec.Vec.len v < y.earlier := by
      simp only [UScalar.lt_equiv,len_eq]; omega
    simp only [go,ite_true]
    obtain ⟨e,read⟩ : ∃ e, y.equations.val[v.val.length]? = some e :=
      ⟨_,List.getElem?_eq_getElem (by omega : v.val.length < y.equations.val.length)⟩
    have get : signature.System.equation y (alloc.vec.Vec.len v) ⦃ x => x = e ⦄ := by
      unfold signature.System.equation
      simp only [deref_val,fetch,len_eq,read,bind_ok]
      exact returns rfl rfl
    step with get as ⟨x,eq⟩
    subst eq
    obtain ⟨w,push,grown⟩ := RustM2.push v
      ({own := x.own, parameters := x.own, dependencies := alloc.vec.Vec.new signature.seal.Demand} :
        signature.seal.Plan) (by omega)
    rw [push,bind_ok]
    refine WP.spec_mono (ih w (by rw [grown]; simp; omega)) fun u all z mem => ?_
    rcases all z mem with old | new
    · rw [grown] at old
      rcases List.mem_append.mp old with old | last
      · exact .inl old
      · rw [List.mem_singleton.mp last]
        exact .inr ⟨x,List.mem_of_getElem? read,rfl,rfl⟩
    · exact .inr new

/-- **The answers and the plans.** -/
theorem prepare_runs (d : signature.Selection) (few : d.answers.val.length ≤ d.system.equations.val.length)
    (low : d.system.earlier.val ≤ d.system.equations.val.length) :
    signature.Selection.prepare d ⦃ e => e = {d with answers := e.answers, plans := e.plans} ∧
      e.answers.val = d.answers.val ++ List.replicate (d.system.equations.val.length - d.answers.val.length) none ∧
      ∀ x ∈ e.plans.val, x ∈ d.plans.val ∨ ∃ e ∈ d.system.equations.val, x.own = e.own ∧ x.parameters = e.own ⦄ := by
  unfold signature.Selection.prepare
  refine via _ (prepare_loop0_runs _ d rfl few) ?_
  rintro r ⟨v,rfl,all⟩
  simp only [uncurry_apply_pair]
  step with prepare_loop1_runs d.system low _ d.plans rfl as ⟨p,plans⟩
  exact ⟨all,plans⟩

end RustM4.Configured.SourceSelecting
