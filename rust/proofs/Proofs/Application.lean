import Proofs.Continuation

/-! Composition at the real outer call. A rejected gate cannot enter a body or demand a supplied computation. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def formArgs (w : Invocation) :=
  evaluation.form w.head (alloc.vec.Vec.deref w.app.arguments) Execution.fresh

def call (w : Invocation) :=
  evaluation.call w.head w.app.site (alloc.vec.Vec.deref w.app.arguments) Execution.fresh

def program (w : Invocation) :=
  elaboration.Program.Call w.head w.app.site w.app.arguments

def remaining (w : Invocation) (r : evaluation.State) :=
  r.events.val ++ [evaluation.Event.Body w.app.site.start]

variable {w : Invocation} {s : EvalState} {r : evaluation.State} {xs : List Slot}
    {cells : Vec evaluation.Cell}

theorem applied (formed : w.formArgs = .ok (.Ok cells,r)) (same : cells.val = xs.map Slot.cell)
    (original : Formed w .empty s xs) (start : Coherent w r.publication s)
    (gate : needAcceptsCardinality w.ps xs.length = true)
    (room : (r.events.val.length + 1 : Nat) + 2 * xs.length ≤ Usize.max) :
    Applied w xs (w.remaining r) s w.call := by
  have slice : (alloc.vec.Vec.deref cells).val = xs.map Slot.cell := by rw [deref_val,same]
  unfold formArgs at formed
  by_cases ne : xs = []
  · subst xs
    obtain ⟨r',t,run,events,post,ext,live⟩ :=
      empty_run slice start gate (by omega) w.app.site .Root
    simp only [Applied,requested_empty,no_visits,List.append_nil,no_attempts,List.map_nil,none_bad]
    refine ⟨r',t,events,post,(original.ext.trans ext).completions,.Single w.zeroItem,?_,live⟩
    simp [call,evaluation.call,formed,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,same,run]
  · obtain ⟨choice,run,pick⟩ := select slice gate w.app.site .Root
    obtain ⟨ev,pushed,add⟩ := push r.events (.Body w.app.site.start) (by omega)
    have cap : ev.val.length + 2 * xs.length ≤ Usize.max := by simpa [add] using room
    have result := accepted ne gate pick (r := {r with events := ev}) start original cap
    have eq : w.call = w.continuation {r with events := ev} choice := by
      cases choice <;>
        simp [call,evaluation.call,formed,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,
          same,ne,run,pushed,continuation,fixed]
      rfl
    rw [eq,remaining,← add]
    exact result

theorem rejected (formed : w.formArgs = .ok (.Ok cells,r)) (same : cells.val = xs.map Slot.cell)
    (original : Formed w .empty s xs) (start : Coherent w r.publication s)
    (bad : needAcceptsCardinality w.ps xs.length = false) :
    ∃ a t, w.call = .ok (.Err (.Arity a),r) ∧ Blame w w.app.site xs.length .Root a ∧
      Coherent w r.publication t ∧ completed t = [] ∧
      (w.dispatchSlots xs).runState s = (.error (w.outerFailure xs.length),t) := by
  have slice : (alloc.vec.Vec.deref cells).val = xs.map Slot.cell := by rw [deref_val,same]
  unfold formArgs at formed
  by_cases ne : xs = []
  · subst xs
    obtain ⟨a,t,run,info,post,ext,live⟩ := empty_reject slice start bad w.app.site .Root
    refine ⟨a,t,?_,info,post,(original.ext.trans ext).completions,live⟩
    simp [call,evaluation.call,formed,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,same,run]
  · obtain ⟨a,run,info⟩ := reject slice bad w.app.site .Root
    refine ⟨a,s,?_,info,start,original.ext.completions,?_⟩
    · simp [call,evaluation.call,formed,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,
        same,ne,run]
    · apply nonempty_error (by simp [ne])
      have rejectedCount : needAcceptsCardinality w.ps
          (((xs.map (Slot.sourced w)).map Prod.fst).length) = false := by simpa using bad
      simpa only [List.length_map,outerFailure] using (refused (s := s) rejectedCount)

theorem requests_sublist (gate : needAcceptsCardinality w.ps xs.length = true) :
    (w.requested xs).Sublist (xs.map Slot.arg) := by
  have yes : needAcceptsCardinality w.ps (xs.map Slot.arg).length = true := by rwa [List.length_map]
  have conserve := (need_level_sources_conserve_the_supply w.ps _ w.valid yes).1
  unfold requested requests
  cases w.app.body.term with
  | Reference n =>
    apply List.Sublist.trans List.filter_sublist
    change ((needLevelSources w.ps (xs.map Slot.arg))[w.ns.idxOf (ident w.text n)]?.toList.flatMap
      NeedSource.items).Sublist _
    cases h : (needLevelSources w.ps (xs.map Slot.arg))[w.ns.idxOf (ident w.text n)]? with
    | none => exact List.nil_sublist _
    | some src =>
      have sub := (List.singleton_sublist.mpr (List.mem_of_getElem? h)).flatMap NeedSource.items
      rw [conserve] at sub
      exact sub
  | _ => exact List.nil_sublist _

theorem attempts_unique (gate : needAcceptsCardinality w.ps xs.length = true)
    (positions : xs.map Slot.arg = w.supplyArgs w.app.arguments.val) :
    (Elab.starts (attempted w.zero (w.requested xs))).Nodup := by
  have sub := (attempts_sublist w.zero _).trans (requests_sublist gate)
  rw [positions] at sub
  have all := sub.trans (List.filter_sublist (p := contributes w.app.body.term)
    (l := w.app.arguments.val))
  exact w.ready.source.distinct.sublist (all.map _)

theorem call_bound (events : r.events.val = visits .Spread w.zero (spreads w.app.arguments.val))
    (positions : xs.map Slot.arg = w.supplyArgs w.app.arguments.val) :
    (r.events.val.length + 1 : Nat) + 2 * xs.length ≤ Usize.max := by
  have size := w.ready.source.size
  have lim : (spreads w.app.arguments.val).length ≤ w.app.arguments.val.length :=
    List.length_filter_le _ _
  have amount : xs.length ≤ w.app.arguments.val.length := by
    rw [← List.length_map (f := Slot.arg),positions]
    exact List.length_filter_le _ _
  rw [events]
  have visitBound := visits_length .Spread w.zero (spreads w.app.arguments.val)
  have := room
  omega

end Execution.Invocation
end RustM2
