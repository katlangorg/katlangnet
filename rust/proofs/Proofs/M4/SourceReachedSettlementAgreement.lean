import Proofs.M4.SourceReachedSettlementObserve
import Proofs.M4.SourceScheduledSettlementReschedule

/-! The three agreement calls of one round. Each keeps the state between two
visits, also when it stops the meter. Two facts about the meter are needed
beside that state. Its spare work leaves room for the waits that nobody paid
for, and it has paid for every excluded name. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas.Std katlang_kernel RustM2 Ownership SourceScheduledSettlement Agreed
open katlang_kernel.«structure».solve (Queue Layers)

variable {g : graph.Graph} {z s : scope.Scopes} {n : Nat} {q : Queue} {l : Layers}
  {f : «structure».Facts} {m : budget.Meter}

/-- What a meter must already have paid for before an agreement round. -/
structure Fair (g : graph.Graph) (z : scope.Scopes) (l : Layers) (f : «structure».Facts)
    (m : budget.Meter) : Prop where
  slack : Slack g z 302 m
  raw : Lacking m l.raw
  lower : Lacking m l.lower
  formation : Lacking m f

theorem Agreed.Lacking.later {t : budget.Meter} (h : Lacking m f) (more : Worked m t) :
    Lacking t f := fun clean =>
  (h (more.clean clean)).trans more.work

theorem Fair.later {t : budget.Meter} (h : Fair g z l f m) (more : Worked m t) :
    Fair g z l f t :=
  ⟨h.slack.later more,h.raw.later more,h.lower.later more,h.formation.later more⟩

private theorem worked (h : Steady g z n q s l f m) {t : budget.Meter} (more : Worked m t) :
    Steady g z n q s l f t := by
  have work := more.work
  have move : ∀ v, Layered g m v → Layered g t v := fun v k =>
    ⟨k.held,by rw [more.storage]; exact k.answers,by have := k.offered; omega⟩
  exact {h with
    listeners := ⟨h.listeners.read,h.listeners.rows,h.listeners.keys,
      fun clean => by rw [more.storage]; exact h.listeners.paid (more.clean clean)⟩
    raw := move _ h.raw, lower := move _ h.lower, formation := move _ h.formation
    limit := by rw [more.limit]; exact h.limit
    stored := by rw [more.storage,more.limit]; exact h.stored
    chosen := by have := h.chosen; omega
    refused := by have := h.refused; omega}

private theorem roomy {t : budget.Meter} (room : Schedule.Room q m) (more : Worked m t) :
    Schedule.Room q t := by
  have := more.work
  unfold Schedule.Room at room ⊢
  rw [more.cap]
  omega

private theorem observed (h : Steady g z n q s l f m) (seats : Seated g z)
    (few : g.bodies.val.length < Usize.max) (slack : Slack g z 302 m) {v : «structure».Facts}
    (layer : Layered g m v) (lacks : Lacking m v) (form : Bool) :
    ∃ b u t, «structure».agreement.observe g s v m form = .ok (b,u,t) ∧ Worked m t ∧
      Layered g t u ∧ Lacking t u ∧ u.summaries = v.summaries := by
  have order : s.order = z.order := by rw [h.same]
  have here : Seated g s := by
    intro a k low place
    rw [order]
    exact seats a k low (by rw [h.same] at place; exact place)
  have spare : Slack g s 302 m := by
    obtain ⟨a,b,c⟩ := slack
    exact ⟨by rwa [order],by rwa [order],c⟩
  obtain ⟨⟨b,u,t⟩,run,seen⟩ := finishes (observe_runs h.ground here layer.held few spare lacks form)
  refine ⟨b,u,t,run,seen.worked,⟨seen.held,?_,?_⟩,seen.lacking,
    seen.summaries⟩
  · rw [seen.offers,seen.worked.storage]
    exact layer.answers
  · rw [seen.offers]
    have := seen.worked.work
    have := layer.offered
    omega

/-- Agreement over the raw layer returns and keeps the state. -/
theorem raw_observed (h : Steady g z n q s l f m) (seats : Seated g z) (room : Schedule.Room q m)
    (few : g.bodies.val.length < Usize.max) (fair : Fair g z l f m) :
    ∃ b u t, «structure».agreement.observe g s l.raw m false = .ok (b,u,t) ∧ Worked m t ∧
      Steady g z n q s {l with raw := u} f t ∧ Schedule.Room q t ∧
      Fair g z {l with raw := u} f t ∧ u.summaries = l.raw.summaries := by
  obtain ⟨b,u,t,run,more,layer,lacks,same⟩ := observed h seats few fair.slack h.raw fair.raw false
  exact ⟨b,u,t,run,more,{worked h more with raw := layer},roomy room more,
    {fair.later more with raw := lacks},same⟩

/-- Agreement over the lower layer returns and keeps the state. -/
theorem lower_observed (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) (few : g.bodies.val.length < Usize.max) (fair : Fair g z l f m) :
    ∃ b u t, «structure».agreement.observe g s l.lower m false = .ok (b,u,t) ∧ Worked m t ∧
      Steady g z n q s {l with lower := u} f t ∧ Schedule.Room q t ∧
      Fair g z {l with lower := u} f t ∧ u.summaries = l.lower.summaries := by
  obtain ⟨b,u,t,run,more,layer,lacks,same⟩ := observed h seats few fair.slack h.lower fair.lower false
  exact ⟨b,u,t,run,more,{worked h more with lower := layer},roomy room more,
    {fair.later more with lower := lacks},same⟩

/-- Agreement over the formation layer returns and keeps the state. -/
theorem formation_observed (h : Steady g z n q s l f m) (seats : Seated g z)
    (room : Schedule.Room q m) (few : g.bodies.val.length < Usize.max) (fair : Fair g z l f m) :
    ∃ b u t, «structure».agreement.observe g s f m true = .ok (b,u,t) ∧ Worked m t ∧
      Steady g z n q s l u t ∧ Schedule.Room q t ∧ Fair g z l u t ∧
      u.summaries = f.summaries := by
  obtain ⟨b,u,t,run,more,layer,lacks,same⟩ :=
    observed h seats few fair.slack h.formation fair.formation true
  exact ⟨b,u,t,run,more,{worked h more with formation := layer},roomy room more,
    {fair.later more with formation := lacks},same⟩

end RustM4.Configured.SourceReachedSettlement
