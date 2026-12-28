import Proofs.M4.HostWalk
import Proofs.M4.ChargeRules
import Proofs.M4.HostInitial

/-! Composition from the actual meter and visit stack. A stopped clock
takes precedence over every provisional semantic result. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Regions (Incoming)

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat}

def answer (result : Meter × Option admission.Verdict) : admission.Verdict :=
  match result.1.failure with
  | none => result.2.getD .Admitted
  | some reason => .Limit reason

/-- The measured call, including the first stack entry and the actual
meter returned by the extracted loop. A limit is possible exactly when
that meter records the same failure, even if a rule would also refuse.
This is a trace of the implementation, separate from the size bound. -/
def Measured (g : graph.Graph) (s : admission.order.Order) (root : Part)
    (verdict : admission.Verdict) : Prop :=
  ∃ policy clock c R m ch h a b t out,
    budget.Policy.standard = .ok policy ∧ budget.Meter.new g policy = .ok clock ∧
    catalog.Catalog.new = .ok c ∧ admission.regions.Regions.new g s clock = .ok (R,m) ∧
    admission.aliases.Chains.new = .ok ch ∧ admission.invariants.Heads.new = .ok h ∧
    walk.Pending.new Job = .ok a ∧
    walk.Pending.push a (.Enter ⟨root,0#usize,none,0#usize⟩ : Job) = .ok b ∧
    admission.validation.check_loop g s ⟨c,R,ch,h,m,none,b⟩ = .ok (t,out) ∧
    InitialMeter g clock ∧ Account g m ∧ Account g t ∧
    answer (t,out) = verdict ∧
    ∀ reason, verdict = .Limit reason ↔ t.failure = some reason

private theorem terminal {v : Validation} {P : admission.Verdict → Prop}
    (halt : Halt g s v P) :
    ∃ result, admission.validation.check_loop g s v = .ok result ∧
      Account g result.1 ∧ (result.1.failure = none → P (answer result)) := by
  obtain ⟨clock,out,go,account,sem⟩ := halt
  refine ⟨(clock,out),go,account,?_⟩
  intro clear
  obtain ⟨bad,rfl,ok⟩ := sem clear
  change clock.failure = none at clear
  simpa [answer,clear] using ok

private theorem checked_loop (wd : World g d root s keep R w)
    (deep : s.after.val.length + 1 ≤ Usize.max) {v : Validation}
    (live : Live g keep R v) (unseen : ∀ q r, ¬Visited v.visited q r)
    (tasks : Stack v.todo [.Enter ⟨root,0#usize,none,0#usize⟩]) :
    ∃ result, admission.validation.check_loop g s v = .ok result ∧
      Account g result.1 ∧
      (result.1.failure = none → Judges g keep [⟨root,[],none⟩] (answer result)) := by
  have mem : root ∈ s.after.val := (wd.survey.reached _).mpr .here
  rcases visit wd _ (finishes_tall wd.survey.finished root mem) .root .nil .none live
      (fun q r hit => (unseen q r hit).elim) tasks (by simpa using deep) with stop|⟨z,calm,_,pass⟩
  · exact terminal (stop.move rfl (fun _ fails => fails []))
  obtain ⟨b,t,run,adv,_,_⟩ := charged z.clock 1#usize
  refine ⟨(t,none),?_,adv.charge calm.live.charged,?_⟩
  · rw [calm.run,admission.validation.check_loop]
    cases b <;> simp [calm.live.calm,core.option.Option.is_none,run,Stack.nil calm.stack]
  intro clear
  change t.failure = none at clear
  simpa [answer,clear] using pass.judges [] .Admitted .done

theorem validated (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (marks : ∀ i, keep i = true ↔ Entry s.active i 0#usize ())
    (stock : Stocked g w) (one : s.after.val.Nodup) (deep : s.after.val.length + 1 ≤ Usize.max) :
    ∃ v, admission.validation.check g s root = .ok v ∧ Limits g v ∧ Measured g s root v ∧
      (Exhausted g v ∨ Judges g keep [⟨root,[],none⟩] v) := by
  obtain ⟨policy,clock,standard,init,startClock⟩ := Cost.standard g
  obtain ⟨R,m,regions,billed,recorded⟩ :=
    Regions.build table sv (surveyed_nodes table here sv) one clock
  have paid : Account g m := billed.charge (.start startClock)
  obtain ⟨c,make',memo,unseen⟩ := Memo.fresh m
  obtain ⟨ch,make,contexts,slots,aligned,len,blank'⟩ := blank
  obtain ⟨h,new,kept⟩ := Kept.fresh g
  obtain ⟨a,start,empty⟩ := Stack.fresh Job
  obtain ⟨b,push,tasks⟩ := Stack.push empty (.Enter ⟨root,0#usize,none,0#usize⟩ : Job)
    (by have := RustM2.room; simp; omega)
  have known : Known g keep ch.slots.val ch.known [] := by
    refine ⟨⟨aligned,?_,by simp,?_⟩,by simp⟩
    · simp [len]
    · intro i k u
      constructor
      · intro hit
        exact (blank' i k hit).elim
      · simp
  let v : Validation := ⟨c,R,ch,h,m,none,b⟩
  have run : admission.validation.check g s root =
      Aeneas.Std.bind (admission.validation.check_loop g s v) fun result => .ok (answer result) := by
    unfold admission.validation.check
    simp only [standard,init,make',regions,make,new,start,push,bind_ok,uncurry_apply_pair]
    congr 1
    funext result
    rcases result with ⟨t,out⟩
    cases flag : t.failure <;> cases out <;> simp [answer,flag]
  have receipt : ∃ result, admission.validation.check_loop g s v = .ok result ∧
      Account g result.1 ∧ (result.1.failure = none →
        Judges g keep [⟨root,[],none⟩] (answer result)) := by
    by_cases ok : m.failure = none
    · have wd : World g d root s keep R w :=
        ⟨table,here,sv,marks,stock,recorded.storage,
          fun q seen _ => recorded.exactly ok ((sv.reached q).mpr seen),
          Regions.reach table sv marks recorded ok⟩
      have live : Live g keep R v := ⟨contexts,by simp [v,slots],⟨[],known,by simp⟩,
        ⟨[],kept⟩,memo,rfl,rfl,ok,paid⟩
      exact checked_loop wd deep live unseen tasks
    obtain ⟨result,go,account,absurdStop⟩ :=
      terminal (P := fun _ => False) (v := v) (exhausted_loop (s := s) paid ok)
    exact ⟨result,go,account,fun clear => (absurdStop clear).elim⟩
  obtain ⟨⟨t,out⟩,go,account,judged⟩ := receipt
  change Account g t at account
  change t.failure = none → _ at judged
  have reason : ∀ why, answer (t,out) = .Limit why ↔ t.failure = some why := by
    intro why
    cases flag : t.failure with
    | none => exact iff_of_false ((judged flag).no_limit why) (by simp)
    | some stop => simp [answer,flag]
  have paidAt : Measured g s root (answer (t,out)) :=
    ⟨policy,clock,c,R,m,ch,h,a,b,t,out,standard,init,make',regions,make,new,start,
      push,go,startClock,paid,account,rfl,reason⟩
  refine ⟨answer (t,out),by rw [run,go,bind_ok],?_,paidAt,?_⟩
  · cases flag : t.failure with
    | none => exact (judged flag).limits account flag
    | some stop =>
      exact Exhausted.limits ⟨t,stop,account,flag,(reason stop).mpr flag⟩
  cases flag : t.failure with
  | none => exact .inr (judged flag)
  | some stop => exact .inl ⟨t,stop,account,flag,(reason stop).mpr flag⟩

end RustM4.HostRules
