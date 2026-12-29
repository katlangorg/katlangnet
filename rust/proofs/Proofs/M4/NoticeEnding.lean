import Proofs.M4.NoticeHistory
import Proofs.M4.Route

/-! The two reports issued after the front end chooses the visible
sink. The static limit always precedes the structural refusal. The
cancellation case adds no static-limit diagnostic. -/

namespace RustM4.Reporting

open Aeneas.Std katlang_kernel

def limited : Option budget.Stop → List Event
  | none | some .Cancelled => []
  | some _ => [⟨.Analysis,none,.StaticLimit,.Error⟩]

def structural : Option preflight.Rejection → List Event
  | none => []
  | some f =>
    let site := match f with
      | .Depth _ loc | .Cycle loc => loc
    [⟨.Analysis,site,.Structure f,.Error⟩]

def ending (a : Analysis) : List Event :=
  limited a.meter.failure ++ structural a.structural

theorem limits {a b} (call : check_limits a = .ok b) :
    Writes a.reports b.reports (limited b.meter.failure) := by
  cases stopped : a.meter.failure with
  | none =>
    simp [check_limits,stopped,core.option.Option.is_some] at call
    subst b
    rw [stopped]
    exact .keep rfl
  | some why =>
    cases why <;> simp only [check_limits,stopped,core.option.Option.is_some,Option.isSome_some,
      bind_ok,↓reduceIte,Bool.false_eq_true,uncurry_apply_pair] at call
    all_goals first
      | (cases Result.ok_injective call; exact .keep rfl)
      | (obtain ⟨_,reported,call⟩ := returned call
         cases Result.ok_injective call
         exact .add ⟨.Analysis,none,.StaticLimit,.Error⟩ reported)

theorem structure_report {s r : Bag} {f : preflight.Rejection}
    (call : reports.Reports.structure s f = .ok r) :
    Writes s r (structural (some f)) := by
  cases f with
  | Depth n site =>
    simp only [reports.Reports.structure,bind_ok] at call
    exact .add ⟨.Analysis,site,.Structure (.Depth n site),.Error⟩ call
  | Cycle site =>
    simp only [reports.Reports.structure,bind_ok] at call
    exact .add ⟨.Analysis,site,.Structure (.Cycle site),.Error⟩ call

theorem closing {a b z} (first : check_limits a = .ok b)
    (last : (do
      match b.structural with
      | none => Result.ok b
      | some refusal =>
        let r ← reports.Reports.structure b.reports refusal
        Result.ok {b with reports := r}) = .ok z) :
    Writes a.reports z.reports (ending z) := by
  have wrote := limits first
  cases eq : b.structural with
  | none =>
    simp [eq] at last
    subst z
    simpa [ending,eq,structural] using wrote
  | some f =>
    simp only [eq] at last
    obtain ⟨r,issue,last⟩ := returned last
    cases Result.ok_injective last
    simp only [ending]
    exact .thenDo wrote (structure_report issue)

theorem published {a b} (run : publish a = .ok b) :
    a.reports = b.reports ∧ ending a = ending b := by
  obtain ⟨ready,read,iff⟩ := Route.decision a
  cases ready
  · simp only [publish,read,bind_ok,Bool.false_eq_true,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  cases r : a.root with
  | none =>
    simp only [publish,read,bind_ok,↓reduceIte,r] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨_,_,_,_,rfl,_,_⟩ := Route.on_root run (iff.mp rfl) r
    exact ⟨rfl,rfl⟩

theorem limit_written {a : Analysis} {stop : budget.Stop} (hit : a.meter.failure = some stop)
    (bad : stop ≠ .Cancelled) : ∃ n ∈ ending a, n.reason = .StaticLimit := by
  refine ⟨⟨.Analysis,none,.StaticLimit,.Error⟩,List.mem_append_left _ ?_,rfl⟩
  rw [hit]
  cases stop <;> simp_all [limited]

end RustM4.Reporting
