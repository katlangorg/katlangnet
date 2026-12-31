import Proofs.M4.SourceScheduleCycle
import Proofs.M4.SourceScheduledSettlementDrain

/-! A cycle pass follows stored bodies only. So each of the passes over the
raw, the lower and the formation layer returns, keeps that layer sound and
leaves the queue ready for the next pass. A pass wakes a body at its own
place in the order, hence that place must name the body. All passes of one
round of the solver follow in their order. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {z s : scope.Scopes} {n d : Nat} {q : Queue} {l : Layers}
  {f : «structure».Facts} {m : budget.Meter} {i : graph.Instance}

/-- A step that names no body or a stored one. -/
def Onward (g : graph.Graph) (o : Option Next) : Prop :=
  ∀ x, o = some x → x.body.val < g.bodies.val.length

private theorem Onward.none : Onward g none := by
  rintro _ ⟨⟩

private theorem Onward.some {b : Bool} (low : i.val < g.bodies.val.length) :
    Onward g (some ⟨i,b⟩) := by
  rintro _ ⟨⟩
  exact low

private theorem expansion_runs (q : Ground g s d) (h : Held g f)
    (inside : i.val < g.bodies.val.length) : expansion f g i ⦃ o => Onward g o ⦄ := by
  unfold expansion
  step with summary_runs h inside as ⟨x,_,sum⟩
  cases x.extent <;> branches
  case Ends => ends Onward.none
  case Endless => ends Onward.none
  cases x.complete <;> branches
  · ends Onward.none
  cases x.has_input <;> branches
  · cases row : x.row with
    | none => ends Onward.none
    | some n =>
      dsimp only
      step with stop_runs q h (sum.row n row) as ⟨o,ok⟩
      cases o with
      | none => ends Onward.none
      | some y => ends (Onward.some (ok y rfl).1)
  · ends Onward.none

private theorem direct_expansion_runs (h : Held g f) (inside : i.val < g.bodies.val.length) :
    direct_expansion f i ⦃ o => Onward g o ⦄ := by
  unfold direct_expansion
  step with summary_runs h inside as ⟨x,_,sum⟩
  have target := sum.target
  have wait := sum.wait
  cases x.direct <;> branches
  case Pending =>
    cases x.guard <;> branches
    case Allow =>
      cases one : x.direct_wait with
      | none =>
        cases two : x.direct_target with
        | none => ends Onward.none
        | some y => ends (Onward.some (by rw [two] at target; exact target))
      | some y => ends (Onward.some (by rw [one] at wait; exact wait))
    all_goals ends Onward.none
  all_goals ends Onward.none

/-- Every step of a pass leads to a stored body. -/
theorem onward_runs (q : Ground g s d) (h : Held g f) (inside : i.val < g.bodies.val.length)
    (mode : Path) : successor f g i mode ⦃ o => Onward g o ⦄ := by
  unfold successor
  cases mode <;> branches
  case Receiver => exact expansion_runs q h inside
  case DirectReceiver => exact direct_expansion_runs h inside
  case Target =>
    step with summary_runs h inside as ⟨x,_,sum⟩
    have link := sum.link
    cases x.endpoint <;> branches
    case Pending =>
      cases one : x.link <;> dsimp only
      case Target => ends (Onward.some (by rw [one] at link; exact link))
      all_goals ends Onward.none
    all_goals ends Onward.none
  case Surface =>
    step with summary_runs h inside as ⟨x,_,sum⟩
    have link := sum.link
    cases x.guard <;> branches
    case Allow =>
      cases x.surface <;> branches
      case Pending =>
        cases one : x.link <;> branches
        case Target => ends (Onward.some (by rw [one] at link; exact link))
        all_goals ends Onward.none
      all_goals ends Onward.none
    all_goals ends Onward.none
  case Direct =>
    step with summary_runs h inside as ⟨x,_,sum⟩
    have target := sum.target
    cases x.guard <;> branches
    case Allow =>
      cases x.direct <;> branches
      case Pending =>
        cases one : x.direct_target with
        | none => ends Onward.none
        | some y => ends (Onward.some (by rw [one] at target; exact target))
      all_goals ends Onward.none
    all_goals ends Onward.none

/-- The place of a stored body names that body. -/
def Seated (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ (a : graph.Instance) k, a.val < g.bodies.val.length →
    scope.Scopes.place s a = .ok (some k) → s.order.val[k.val]? = some a

/-- One pass returns. Its layer keeps sound tables and the same open names,
and the queue keeps its readers, its positions and its listeners. -/
theorem cycles_runs (ground : Ground g s d) (seats : Seated g s) (h : Held g f)
    (listeners : Schedule.Listeners s q m) (enrolled : Enrolled s.order.val q)
    (room : Schedule.Positions q ≤ Usize.max) (mode : Path) :
    ∃ u t, «structure».solve.cycles g s f q mode = .ok (u,t) ∧ (Held g u ∧ u.offers = f.offers) ∧
      Schedule.Listeners s t m ∧ Enrolled s.order.val t ∧
      Schedule.Positions t = Schedule.Positions q ∧ t.cursor = q.cursor ∧
      t.waiting.val.length = q.waiting.val.length ∧ t.listeners = q.listeners ∧
      t.registered = q.registered := by
  refine source_scheduled_cycles (V := fun a => a.val < g.bodies.val.length)
    (P := fun u => Held g u ∧ u.offers = f.offers)
    (Q := fun t => Schedule.Listeners s t m ∧ Enrolled s.order.val t ∧
      Schedule.Positions t = Schedule.Positions q ∧ t.cursor = q.cursor ∧
      t.waiting.val.length = q.waiting.val.length ∧ t.listeners = q.listeners ∧
      t.registered = q.registered)
    ground.listed (fun a low => by rw [ground.levels]; exact low)
    (fun a low k place => (List.getElem?_eq_some_iff.mp (seats a k low place)).choose)
    (fun u fine a low _ _ => by rw [fine.1.summaries]; exact low)
    (fun u fine a low _ _ => finishes (onward_runs ground fine.1 low mode)) ?_ ?_ ⟨h,rfl⟩
    ⟨listeners,enrolled,rfl,rfl,rfl,rfl,rfl⟩
  · intro u fine a low _ _ x back edit
    obtain ⟨⟨y,write⟩,run,_,sum,keep⟩ := finishes (edit_runs fine.1 low)
    simp only [edit,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    have next : ∀ v, Summed g v → Held g (back v) ∧ (back v).offers = f.offers := fun v whole =>
      ⟨(keep v whole).1,(keep v whole).2.trans fine.2⟩
    exact ⟨next _ ⟨sum.row,sum.link,trivial,sum.surface,sum.direct,sum.target,sum.wait,
        sum.providers,sum.inputs⟩,
      next _ ⟨sum.row,sum.link,sum.endpoint,low,sum.direct,sum.target,sum.wait,sum.providers,
        sum.inputs⟩,
      next _ ⟨sum.row,sum.link,sum.endpoint,sum.surface,low,sum.target,sum.wait,sum.providers,
        sum.inputs⟩,
      next _ ⟨sum.row,sum.link,sum.endpoint,sum.surface,sum.direct,sum.target,sum.wait,
        sum.providers,sum.inputs⟩,
      next _ ⟨sum.row,sum.link,sum.endpoint,sum.surface,sum.direct,sum.target,sum.wait,
        sum.providers,sum.inputs⟩⟩
  · rintro t ⟨good,known,same,cursor,flags,rows,keys⟩ a low k place
    have mem := List.mem_of_getElem? (seats a k low place)
    obtain ⟨u,changed,next,places,atEnd,held,back,entries⟩ :=
      good.wake (by rw [ground.levels]; exact low) (same.trans_le room)
    exact ⟨u,changed,next,known.changed mem changed,places.trans same,atEnd.trans cursor,
      held.trans flags,back.trans rows,entries.trans keys⟩

private theorem Steady.pass (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) {v : «structure».Facts} (layer : Layered g m v) (mode : Path) :
    ∃ u t, «structure».solve.cycles g s v q mode = .ok (u,t) ∧ Layered g m u ∧
      Steady g z n t s l f m ∧ Schedule.Room t m ∧ t.cursor = q.cursor := by
  have order : s.order = z.order := by rw [h.same]
  have here : Seated g s := by
    intro a k low place
    rw [order]
    exact seats a k low (by rw [h.same] at place; exact place)
  obtain ⟨u,t,run,⟨held,same⟩,listeners,enrolled,places,cursor,_,rows,_⟩ :=
    cycles_runs h.ground here layer.held h.listeners (by rw [order]; exact h.enrolled)
      (by have := room; unfold Schedule.Room at this; omega) mode
  refine ⟨u,t,run,⟨held,by rw [same]; exact layer.answers,by rw [same]; exact layer.offered⟩,
    {h with listeners := listeners, enrolled := by rw [← order]; exact enrolled,
            slots := by rw [rows]; exact h.slots},?_,cursor⟩
  unfold Schedule.Room
  rw [places]
  exact room

/-- One pass over the raw layer keeps the state between two visits. -/
theorem Steady.raw_cycles (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) (mode : Path) :
    ∃ u t, «structure».solve.cycles g s l.raw q mode = .ok (u,t) ∧
      Steady g z n t s {l with raw := u} f m ∧ Schedule.Room t m ∧ t.cursor = q.cursor := by
  obtain ⟨u,t,run,layer,keep,left⟩ := h.pass seats room h.raw mode
  exact ⟨u,t,run,{keep with raw := layer},left⟩

/-- One pass over the lower layer keeps the state between two visits. -/
theorem Steady.lower_cycles (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) (mode : Path) :
    ∃ u t, «structure».solve.cycles g s l.lower q mode = .ok (u,t) ∧
      Steady g z n t s {l with lower := u} f m ∧ Schedule.Room t m ∧ t.cursor = q.cursor := by
  obtain ⟨u,t,run,layer,keep,left⟩ := h.pass seats room h.lower mode
  exact ⟨u,t,run,{keep with lower := layer},left⟩

/-- One pass over the formation layer keeps the state between two visits. -/
theorem Steady.formation_cycles (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) (mode : Path) :
    ∃ u t, «structure».solve.cycles g s f q mode = .ok (u,t) ∧
      Steady g z n t s l u m ∧ Schedule.Room t m ∧ t.cursor = q.cursor := by
  obtain ⟨u,t,run,layer,keep,left⟩ := h.pass seats room h.formation mode
  exact ⟨u,t,run,{keep with formation := layer},left⟩

/-- The charge before the passes keeps the state between two visits. -/
theorem Steady.paid (h : Steady g z n q s l f m) (room : Schedule.Room q m) {cost : Usize}
    {u : budget.Meter} (run : budget.Meter.spend m cost = .ok (true,u)) :
    Steady g z n q s l f u ∧ Schedule.Room q u ∧ u.failure = none := by
  obtain ⟨clean,good,storage,top,work,cap⟩ := spent run
  have move : ∀ v, Layered g m v → Layered g u v := fun v k =>
    ⟨k.held,by rw [storage]; exact k.answers,by have := k.offered; omega⟩
  refine ⟨{h with
      listeners := ⟨h.listeners.read,h.listeners.rows,h.listeners.keys,
        fun _ => by rw [storage]; exact h.listeners.paid clean⟩
      raw := move _ h.raw, lower := move _ h.lower, formation := move _ h.formation
      limit := by rw [top]; exact h.limit
      stored := by rw [storage,top]; exact h.stored
      chosen := by have := h.chosen; omega
      refused := by have := h.refused; omega},?_,good⟩
  unfold Schedule.Room at room ⊢
  rw [cap]
  omega

/-- An empty queue starts again and keeps the state between two visits. -/
theorem Steady.emptied {w : Queue} (h : Steady g z n q s l f m) (room : Schedule.Room q m)
    (run : Queue.next q s = .ok (none,w)) : Steady g z n w s l f m ∧ Schedule.Room w m := by
  rw [Queue.next] at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    refine ⟨{h with
      listeners := ⟨by simp,h.listeners.rows,h.listeners.keys,h.listeners.paid⟩
      enrolled := ⟨by simp,h.enrolled.rows⟩},?_⟩
    unfold Schedule.Room Schedule.Positions at room ⊢
    have blank : (alloc.vec.Vec.new graph.Instance).val.length = 0 := by simp
    dsimp only
    rw [blank]
    omega
  | some a =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨seat,_,run⟩ := returned run
    cases seat with
    | none => simp at run
    | some k =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨flag,_⟩,_,run⟩ := returned run
      cases flag <;> simp at run

/-- The calls of the first eight passes of one round, in their order. -/
def Passes (g : graph.Graph) (s : scope.Scopes) (l : Layers) (f : «structure».Facts) (q : Queue)
    (u : Layers) (e : «structure».Facts) (w : Queue) : Prop :=
  ∃ a1 q1, «structure».solve.cycles g s l.raw q .Surface = .ok (a1,q1) ∧
  ∃ a2 q2, «structure».solve.cycles g s a1 q1 .Direct = .ok (a2,q2) ∧
  ∃ b1 q3, «structure».solve.cycles g s l.lower q2 .Surface = .ok (b1,q3) ∧
  ∃ b2 q4, «structure».solve.cycles g s b1 q3 .Direct = .ok (b2,q4) ∧
  ∃ c1 q5, «structure».solve.cycles g s f q4 .Surface = .ok (c1,q5) ∧
  ∃ q6, «structure».solve.cycles g s c1 q5 .Direct = .ok (e,q6) ∧
  ∃ q7, «structure».solve.cycles g s a2 q6 .Target = .ok (u.raw,q7) ∧
    «structure».solve.cycles g s b2 q7 .Target = .ok (u.lower,w)

/-- The calls of the six passes over receivers, in their order. -/
def Receivers (g : graph.Graph) (s : scope.Scopes) (l : Layers) (f : «structure».Facts)
    (q : Queue) (u : Layers) (e : «structure».Facts) (w : Queue) : Prop :=
  ∃ a1 q1, «structure».solve.cycles g s l.raw q .Receiver = .ok (a1,q1) ∧
  ∃ b1 q2, «structure».solve.cycles g s l.lower q1 .Receiver = .ok (b1,q2) ∧
  ∃ c1 q3, «structure».solve.cycles g s f q2 .Receiver = .ok (c1,q3) ∧
  ∃ q4, «structure».solve.cycles g s a1 q3 .DirectReceiver = .ok (u.raw,q4) ∧
  ∃ q5, «structure».solve.cycles g s b1 q4 .DirectReceiver = .ok (u.lower,q5) ∧
    «structure».solve.cycles g s c1 q5 .DirectReceiver = .ok (e,w)

/-- The first eight passes of one round return. -/
theorem Steady.passes (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) :
    ∃ u e w, Passes g s l f q u e w ∧ Steady g z n w s u e m ∧ Schedule.Room w m ∧
      w.cursor = q.cursor := by
  obtain ⟨a1,q1,e1,h1,r1,p1⟩ := h.raw_cycles seats room .Surface
  obtain ⟨a2,q2,e2,h2,r2,p2⟩ := h1.raw_cycles seats r1 .Direct
  obtain ⟨b1,q3,e3,h3,r3,p3⟩ := h2.lower_cycles seats r2 .Surface
  obtain ⟨b2,q4,e4,h4,r4,p4⟩ := h3.lower_cycles seats r3 .Direct
  obtain ⟨c1,q5,e5,h5,r5,p5⟩ := h4.formation_cycles seats r4 .Surface
  obtain ⟨c2,q6,e6,h6,r6,p6⟩ := h5.formation_cycles seats r5 .Direct
  obtain ⟨a3,q7,e7,h7,r7,p7⟩ := h6.raw_cycles seats r6 .Target
  obtain ⟨b3,q8,e8,h8,r8,p8⟩ := h7.lower_cycles seats r7 .Target
  exact ⟨⟨a3,b3⟩,c2,q8,⟨a1,q1,e1,a2,q2,e2,b1,q3,e3,b2,q4,e4,c1,q5,e5,q6,e6,q7,e7,e8⟩,h8,r8,
    by rw [p8,p7,p6,p5,p4,p3,p2,p1]⟩

/-- The six passes over receivers return as well. -/
theorem Steady.receivers (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) :
    ∃ u e w, Receivers g s l f q u e w ∧ Steady g z n w s u e m ∧ Schedule.Room w m ∧
      w.cursor = q.cursor := by
  obtain ⟨a1,q1,e1,h1,r1,p1⟩ := h.raw_cycles seats room .Receiver
  obtain ⟨b1,q2,e2,h2,r2,p2⟩ := h1.lower_cycles seats r1 .Receiver
  obtain ⟨c1,q3,e3,h3,r3,p3⟩ := h2.formation_cycles seats r2 .Receiver
  obtain ⟨a2,q4,e4,h4,r4,p4⟩ := h3.raw_cycles seats r3 .DirectReceiver
  obtain ⟨b2,q5,e5,h5,r5,p5⟩ := h4.lower_cycles seats r4 .DirectReceiver
  obtain ⟨c2,q6,e6,h6,r6,p6⟩ := h5.formation_cycles seats r5 .DirectReceiver
  exact ⟨⟨a2,b2⟩,c2,q6,⟨a1,q1,e1,b1,q2,e2,c1,q3,e3,q4,e4,q5,e5,e6⟩,h6,r6,
    by rw [p6,p5,p4,p3,p2,p1]⟩

end RustM4.Configured.SourceScheduledSettlement
