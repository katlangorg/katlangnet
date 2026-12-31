import Proofs.M4.SourceReachedSettlementRefine
import Proofs.M4.SourceScheduledSettlementCycles

/-! The cover closes over its own queue. Every step pays at least one unit
of work and frees at most one position, so the queue stays short enough. A
refused request or registration leaves a stopped meter and still returns. -/

namespace RustM4.Configured.SourceReachedSettlement.Agreed

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».solve (Changes Queue)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {b d a n k : Nat}
  {x : «structure».agreement.Cover} {i : graph.Instance} {c : Changes} {m t u : budget.Meter}

/-- An observation only adds work, and it never clears a failure. -/
structure Worked (m t : budget.Meter) : Prop where
  cap : t.max_work = m.max_work
  work : m.work.val ≤ t.work.val
  storage : t.storage = m.storage
  limit : t.max_storage = m.max_storage
  clean : t.failure = none → m.failure = none

theorem Worked.refl (m : budget.Meter) : Worked m m := ⟨rfl,le_rfl,rfl,rfl,id⟩

theorem Worked.trans (h : Worked m t) (l : Worked t u) : Worked m u :=
  ⟨l.cap.trans h.cap,h.work.trans l.work,l.storage.trans h.storage,l.limit.trans h.limit,
    fun yes => h.clean (l.clean yes)⟩

theorem halt_runs (m : budget.Meter) (why : budget.Stop) :
    budget.Meter.stop m why ⦃ t => Worked m t ∧ t.failure ≠ none ⦄ := by
  unfold budget.Meter.stop
  cases failed : m.failure with
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte]
    exact returns rfl ⟨⟨rfl,le_rfl,rfl,rfl,by simp⟩,by simp⟩
  | some e =>
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    exact returns rfl ⟨Worked.refl m,by simp [failed]⟩

theorem spend_runs (m : budget.Meter) (amount : Usize) :
    budget.Meter.spend m amount ⦃ b t => Worked m t ∧ (b = true → t.failure = none ∧
      t.work.val = m.work.val + amount.val ∧ amount.val ≤ m.max_work.val - m.work.val) ∧
      (b = false → t.failure ≠ none) ⦄ := by
  have here : m.work.val ≤ Usize.max := by scalar_tac
  have high : m.max_work.val ≤ Usize.max := by scalar_tac
  have sum := Structural.saturated m.work amount
  unfold budget.Meter.spend
  step with sub_runs as ⟨free,eq⟩
  have less : free.val = m.max_work.val - m.work.val := by rw [eq,RustM3.sub_val]
  refine via (fun t => Worked m t ∧ (t.failure = none → t.work.val = m.work.val + amount.val ∧
    amount.val ≤ m.max_work.val - m.work.val)) ?_ (fun t ok => ?_)
  · split
    · step with halt_runs as ⟨t,ok,dead⟩
      exact ⟨ok,fun clean => absurd clean dead⟩
    · next small =>
      have small : ¬ amount.val > free.val := small
      step with SourceScheduledSettlement.add_runs as ⟨v,eq⟩
      have total : v.val = min Usize.max (m.work.val + amount.val) := by rw [eq]; exact sum
      have next : ∀ o, Worked m {m with work := v, cancel_at := o} := fun _ =>
        ⟨rfl,by dsimp only; omega,rfl,rfl,id⟩
      cases m.cancel_at with
      | none => ends ⟨next _,fun _ => ⟨by dsimp only; omega,by omega⟩⟩
      | some limit =>
        dsimp only
        split
        · step with halt_runs as ⟨t,ok,dead⟩
          exact ⟨(next _).trans ok,fun clean => absurd clean dead⟩
        · ends ⟨next _,fun _ => ⟨by dsimp only; omega,by omega⟩⟩
  · refine returns rfl ⟨ok.1,fun yes => ?_,fun no clean => by simp [clean] at no⟩
    have clean : t.failure = none := by
      cases failed : t.failure with
      | none => rfl
      | some e => simp [failed] at yes
    exact ⟨clean,ok.2 clean⟩

/-- What one observation may still spend. -/
def left (m : budget.Meter) : Nat :=
  match m.failure with
  | none => m.max_work.val - m.work.val
  | some _ => 0

theorem left_runs (m : budget.Meter) : budget.Meter.unspent m ⦃ v => v.val = left m ⦄ := by
  unfold budget.Meter.unspent left
  cases m.failure with
  | none => ends RustM3.sub_val _ _
  | some e => ends rfl

/-- A clean meter has already paid for the free heads and for the order. -/
structure Slack (g : graph.Graph) (s : scope.Scopes) (d : Nat) (m : budget.Meter) : Prop where
  heads : ∀ i ∈ s.order.val, left m + (targets g i + (d+2)) ≤ Usize.max
  order : left m + 2*s.order.val.length ≤ Usize.max
  tight : left m < Usize.max

theorem Worked.less (h : Worked m t) : left t ≤ left m := by
  unfold left
  cases failed : t.failure with
  | some e => exact Nat.zero_le _
  | none =>
    rw [h.clean failed]
    have := h.work
    dsimp only
    rw [h.cap]
    omega

theorem Slack.later (h : Slack g s d m) (more : Worked m t) : Slack g s d t := by
  have := more.less
  exact ⟨fun i hit => by have := h.heads i hit; omega,by have := h.order; omega,
    by have := h.tight; omega⟩

/-- The queue that drives the closure of one cover. -/
structure Queued (s : scope.Scopes) (q : Queue) (r : budget.Meter) : Prop where
  listeners : Schedule.Listeners s q r
  enrolled : Enrolled s.order.val q
  slots : q.listeners.val.length = s.order.val.length
  clean : r.failure = none
  stored : r.storage.val ≤ r.max_storage.val

theorem certify_runs (c : Changes) (m : budget.Meter) :
    «structure».solve.Changes.certify c m ⦃ b t => Worked m t ∧ (b = true → t.failure = none ∧
      m.work.val + c.reads.val ≤ t.work.val ∧ left t + 1 ≤ left m) ∧
      (b = false → t.failure ≠ none) ⦄ := by
  unfold «structure».solve.Changes.certify
  step with SourceScheduledSettlement.add_runs as ⟨v,eq⟩
  have total := one_more c.reads
  rw [← eq] at total
  have small : c.reads.val ≤ Usize.max := by scalar_tac
  have wide := RustM2.room
  step with spend_runs as ⟨b,t,ok,paid,dead⟩
  refine ⟨ok,fun yes => ?_,dead⟩
  obtain ⟨clean,work,room⟩ := paid yes
  refine ⟨clean,by omega,?_⟩
  unfold left
  rw [clean,ok.clean clean]
  dsimp only
  rw [ok.cap]
  omega

private theorem close_loop (q : Ground g s d) (seats : Seated g s) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) : ∀ (z : Nat) (x : «structure».agreement.Cover)
    (m : budget.Meter) (w : Queue) (r : budget.Meter), left m < z →
    Covers g.bodies.val.length x → Slack g s d m → Queued s w r →
    Schedule.Positions w + left m ≤ Usize.max →
    «structure».agreement.Cover.close_loop s x g f m w r ⦃ y t =>
      Covers g.bodies.val.length y ∧ Worked m t ⦄ := by
  intro z
  induction z with
  | zero => intro _ _ _ _ low; omega
  | succ z ih =>
    intro x m w r low cover slack queue room
    rw [«structure».agreement.Cover.close_loop.eq_def]
    rcases SourceScheduledProcess.next queue.listeners.read with
      ⟨_,step,_,_⟩ | ⟨i,v,level,step,_⟩
    · rw [step,bind_ok]
      exact returns rfl ⟨cover,.refl m⟩
    rw [step,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨mem,entries,rows,keys⟩ := advanced step
    have listed := queue.enrolled.entries i mem
    have inside := q.listed i listed
    have freed := Schedule.next_positions step
    step with left_runs as ⟨free,eq⟩
    refine via _ (Owed.start (g := g) free) (fun c fresh => ?_)
    obtain ⟨fresh,_⟩ := fresh
    rw [eq] at fresh
    step with refine_runs q h few cover inside listed slack.tight fresh (slack.heads i listed)
      as ⟨grown,y,e,good,owed⟩
    step with certify_runs as ⟨yes,t,worked,paid,_⟩
    split
    case isFalse => exact returns rfl ⟨good,worked⟩
    next yes =>
    obtain ⟨_,_,less⟩ := paid yes
    have ready : Schedule.Listeners s v r := by
      obtain ⟨one,two,three,four⟩ := queue.listeners
      exact ⟨by rwa [entries],by rwa [rows,keys],by rwa [keys],by rwa [keys]⟩
    have deps : ∀ a ∈ ({e with changed := grown} : Changes).dependencies.val,
        a.val < s.levels.val.length := fun a hit => by rw [q.levels]; exact owed.low a hit
    obtain ⟨w1,r1,sub,w2,wake,after,same,_,_,size,_,_,_,_⟩ := ready.notify
      (d := {e with changed := grown}) (by rw [q.levels]; exact inside) deps
      (fun a hit _ k at_ => by
        rw [rows,queue.slots]
        exact (List.getElem?_eq_some_iff.mp (seats a k (owed.low a hit) at_)).choose)
      queue.clean (by omega)
    have sub : Queue.subscribe v s i e r = .ok (w1,r1) := sub
    obtain ⟨known,store⟩ := Enrolled.subscribe (q := v)
      ⟨by rw [entries]; exact queue.enrolled.entries,by rw [rows]; exact queue.enrolled.rows⟩
      listed queue.stored sub
    rw [sub,bind_ok]
    simp only [uncurry_apply_pair]
    cases failed : r1.failure with
    | some why =>
      simp only [Option.isSome_some,↓reduceIte]
      step with halt_runs as ⟨t',stopped,_⟩
      exact ⟨good,worked.trans stopped⟩
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      have slots : w2.listeners.val.length = s.order.val.length := by
        rw [size,rows]
        exact queue.slots
      have go : ∀ w', Schedule.Listeners s w' r1 → Schedule.Positions w' = Schedule.Positions v →
          w'.listeners.val.length = s.order.val.length → Enrolled s.order.val w' →
          «structure».agreement.Cover.close_loop s y g f t w' r1 ⦃ y t =>
            Covers g.bodies.val.length y ∧ Worked m t ⦄ := by
        intro w' after same slots enrolled
        obtain ⟨⟨y',t'⟩,run,last,more⟩ := finishes (ih y t w' r1 (by omega) good
          (slack.later worked) ⟨after,enrolled,slots,failed,store⟩ (by omega))
        exact returns run ⟨last,worked.trans more⟩
      cases grown with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at wake ⊢
        cases Result.ok_injective wake
        exact go w1 after same slots known
      | true =>
        simp only [↓reduceIte] at wake ⊢
        rw [wake,bind_ok]
        exact go w2 after same slots (known.changed listed wake)

/-- The cover closes on any meter with the stated room. -/
theorem close_runs (q : Ground g s d) (seats : Seated g s) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (cover : Covers g.bodies.val.length x)
    (slack : Slack g s d m) : «structure».agreement.Cover.close x g s f m ⦃ y t =>
      Covers g.bodies.val.length y ∧ Worked m t ⦄ := by
  have stored : SourceScheduledQueue.Stored s s.order.val := fun i hit =>
    ⟨_,List.getElem?_eq_getElem (by rw [q.levels]; exact q.listed i hit)⟩
  obtain ⟨w,make,cursor,part,flags,rows,keys,none_⟩ := SourceScheduledQueue.created stored
  have blank : ∀ row ∈ w.listeners.val, row.val = [] := by
    intro row hit
    rw [rows] at hit
    cases List.eq_of_mem_replicate hit
    rfl
  unfold «structure».agreement.Cover.close budget.Meter.apart
  rw [make,bind_ok,bind_ok]
  refine close_loop q seats h few (left m + 1) x m w _ (Nat.lt_succ_self _) cover slack ?_ ?_
  · refine ⟨⟨fun i hit => ?_,fun row hit => ?_,keys,fun _ => by simp [none_]⟩,
      ⟨fun i hit => part.subset hit,fun row hit => by simp [blank row hit]⟩,by simp [rows],rfl,by simp⟩
    · rw [q.levels]
      exact q.listed i (part.subset hit)
    · simp [blank row hit]
  · have one := part.length_le
    have two : w.waiting.val.count false ≤ w.waiting.val.length := List.count_le_length
    have := slack.order
    unfold Schedule.Positions
    omega

end RustM4.Configured.SourceReachedSettlement.Agreed
