import Proofs.M4.IdleReplay
import Proofs.M4.IdleSelection

/-! No scheduled work and a clear meter. The returned selection
contains the original native signatures, an empty range for unit
zero and one unused position for each allocated expression. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

open Lifting

variable {a b : signature.Selection}

theorem unused (start : signature.Selection.empty = .ok a)
    (openAt : Reopened g a b) : Unused b := by
  have before : a.system.uses.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
      catalog.Catalog.new,bind_ok] at start
    cases Result.ok_injective start
    rfl
  intro j lt
  simp [openAt.uses,before] at lt
  simp [openAt.uses,before,lt]

def selected (a : signature.Selection) := {chosen a with finished := true}

theorem choose (ready : Seed a) (quiet : Unused a) (head : SourceImage.Reserved g)
    (empty : s.order.val = []) (regionsAt : s.regions.val = []) (ok : Clear m)
    (settled : f.settled = true) (plain : f.spreads = false)
    (map : overlay.Map) (setup : signature.Selection.reopen b g = .ok a) :
    signature.complete g s f map b m = .ok (g,selected a,m) := by
  have no := refusal (a := chosen a) ready.interrupted rfl
  have done := prepare_rewrite (a := chosen a) head ready.answers quiet ready.order empty plain map m
  have prep := prepare ready
  simp only [signature.complete,setup,bind_ok,settled,ite_true,ok.active,core.option.Option.is_some,
    Option.isSome,Bool.false_eq_true,ite_false,equations empty regionsAt ok g f ready,
    uncurry_apply_pair,prep,core.option.Option.is_none,Option.isNone,select ready regionsAt ok,
    no,done,selected]

theorem complete_selection (head : SourceImage.Reserved g)
    (empty : s.order.val = []) (regionsAt : s.regions.val = []) (ok : Clear m)
    (settled : f.settled = true) (plain : f.spreads = false)
    (map : overlay.Map) (start : signature.Selection.empty = .ok a) :
    ∃ b, signature.complete g s f map a m = .ok (g,selected b,m) ∧
      Reopened g a b ∧ Seed b ∧ Unused b := by
  obtain ⟨b,step,opened⟩ := reopen (CanReopen.initial g start)
  have init := seed start step
  have stable := unused start opened
  exact ⟨b,choose init stable head empty regionsAt ok settled plain map step,opened,init,stable⟩

end RustM4.Configured.Idle
