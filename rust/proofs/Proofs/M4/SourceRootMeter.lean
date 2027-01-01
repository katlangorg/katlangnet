import Proofs.M4.SourceGraphGuard
import Proofs.M4.SourceEnvelope
import Proofs.M4.InitialCharge

/-! A source start has two size checks. The host meter still tests
its original node and link counts. A stop from that computation is
retained. A cancellation from loading comes next. The extra source
test comes last and cannot displace either earlier failure. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

namespace SourceGraphRoom

abbrev Beyond (g : graph.Graph) (p : budget.Policy) : Prop :=
  quarter p < Host.Storage.cells g ∨ quarter p < g.members.val.length

theorem beyond_iff {g : graph.Graph} {p : budget.Policy} :
    Beyond g p ↔ ¬Fits g p := by
  unfold Beyond Fits
  omega

end SourceGraphRoom

def rootStop (g : graph.Graph) (p : budget.Policy) (cancelled : Bool) : Option budget.Stop :=
  if p.cancel_at = some 0#usize then some .Cancelled
  else if Excess g p then some .Source
  else if cancelled then some .Cancelled
  else if SourceGraphRoom.Beyond g p then some .Source else none

theorem root_clear {g : graph.Graph} {p : budget.Policy} {cancelled : Bool} :
    rootStop g p cancelled = none ↔ p.cancel_at ≠ some 0#usize ∧ ¬Excess g p ∧
      cancelled = false ∧ SourceGraphRoom.Fits g p := by
  by_cases cancel : p.cancel_at = some 0#usize
  · simp [rootStop,cancel]
  by_cases excess : Excess g p
  · simp [rootStop,cancel,excess]
  cases cancelled with
  | true => simp [rootStop,cancel,excess]
  | false =>
    by_cases large : SourceGraphRoom.Beyond g p
    · simp [rootStop,cancel,excess,large,SourceGraphRoom.beyond_iff.mp large]
    have fits : SourceGraphRoom.Fits g p := by
      by_contra outside
      exact large (SourceGraphRoom.beyond_iff.mpr outside)
    simp [rootStop,cancel,excess,large,fits]

/-- The four calls between the standard meter and structural preflight
in the extracted source entry. The start of a submitted graph has none
of these four stages. -/
def RootClock (g : graph.Graph) (p : budget.Policy) (cancelled : Bool)
    (m : budget.Meter) : Prop :=
  ∃ initial capped loaded large,
    budget.Meter.new g p = .ok initial ∧
    budget.Meter.for_source initial = .ok capped ∧
    (if cancelled then budget.Meter.stop capped .Cancelled else Result.ok capped) = .ok loaded ∧
    budget.overgrown g p = .ok large ∧
    (if large then budget.Meter.stop loaded .Source else Result.ok loaded) = .ok m

namespace RootClock

variable {g : graph.Graph} {p : budget.Policy} {cancelled : Bool} {m : budget.Meter}

private theorem stop (a : budget.Meter) (b : Bool) (reason : budget.Stop) :
    ∃ z, (if b then budget.Meter.stop a reason else Result.ok a) = .ok z ∧
      z.failure = (if b then a.failure.orElse (fun _ => some reason) else a.failure) ∧
      z.work = a.work ∧ z.max_work = a.max_work ∧ z.cancel_at = a.cancel_at := by
  cases b <;> cases f : a.failure <;>
    simp [budget.Meter.stop,core.option.Option.is_none,f]

theorem total (g : graph.Graph) (p : budget.Policy) (cancelled : Bool) :
    ∃ m, RootClock g p cancelled m := by
  obtain ⟨a,start,_⟩ := meter g p
  obtain ⟨b,cap,_⟩ := SourceGraphRoom.source_cap a
  obtain ⟨c,load,_⟩ := stop b cancelled .Cancelled
  obtain ⟨large,guard,_⟩ := SourceGraphRoom.source_guard g p
  obtain ⟨m,check,_⟩ := stop c large .Source
  exact ⟨m,a,b,c,large,start,cap,load,guard,check⟩

private theorem empty {a b : budget.Meter} (start : budget.Meter.new g p = .ok a)
    (cap : budget.Meter.for_source a = .ok b) : b.work = 0#usize := by
  rw [budget.Meter.for_source] at cap
  obtain ⟨_,_,cap⟩ := returned cap
  obtain ⟨_,_,cap⟩ := returned cap
  cases Result.ok_injective cap
  rw [budget.Meter.new] at start
  obtain ⟨_,_,start⟩ := returned start
  rw [budget.Meter.sized] at start
  obtain ⟨_,_,start⟩ := returned start
  simp only [lift,bind_ok] at start
  obtain ⟨⟨_,_⟩,_,start⟩ := returned start
  simp only [Aeneas.Std.uncurry] at start
  iterate 6 obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  rfl

theorem result (clock : RootClock g p cancelled m) :
    m.failure = rootStop g p cancelled ∧ m.work = 0#usize ∧ m.cancel_at = p.cancel_at ∧
      m.max_work.val ≤ Usize.max / 16 := by
  obtain ⟨a,b,c,large,start,cap,load,guard,check⟩ := clock
  obtain ⟨a',init,policy,_⟩ := meter g p
  have ha := Result.ok_injective (init.symm.trans start)
  subst a'
  obtain ⟨b',bound,kept,token,size⟩ := SourceGraphRoom.source_cap a
  have hb := Result.ok_injective (bound.symm.trans cap)
  subst b'
  obtain ⟨c',run,earlier,w₁,s₁,t₁⟩ := stop b cancelled .Cancelled
  have hc := Result.ok_injective (run.symm.trans load)
  subst c'
  obtain ⟨v,test,fits⟩ := SourceGraphRoom.source_guard g p
  have hv := Result.ok_injective (test.symm.trans guard)
  subst v
  obtain ⟨y,last,later,w₂,s₂,t₂⟩ := stop c large .Source
  have hy := Result.ok_injective (last.symm.trans check)
  subst y
  refine ⟨?_,w₂.trans (w₁.trans (empty start cap)),t₂.trans (t₁.trans (token.trans policy)),?_⟩
  · have eq : SourceGraphRoom.Beyond g p ↔ large = true := by
      rw [SourceGraphRoom.beyond_iff,← fits]
      simp
    rw [later,earlier,kept,initial_stop start]
    unfold rootStop
    simp only [eq]
    cases large <;> cases cancelled <;> split_ifs <;> rfl
  rw [s₂,s₁,size]
  exact min_le_right _ _

theorem clear (clock : RootClock g p cancelled m) :
    m.failure = none ↔ p.cancel_at ≠ some 0#usize ∧ ¬Excess g p ∧
      cancelled = false ∧ SourceGraphRoom.Fits g p := by
  rw [clock.result.1,root_clear]

theorem from_begin {l : Loaded} {a : Analysis} {original root}
    (call : katlang_kernel.begin l = .ok (a,original,root)) :
    RootClock l.program l.deferred.policy l.modules.cancelled a.meter := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨x,init,call⟩ := returned call
  obtain ⟨b,cap,call⟩ := returned call
  obtain ⟨c,load,call⟩ := returned call
  obtain ⟨large,guard,call⟩ := returned call
  obtain ⟨m,check,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨final,_⟩,enter,call⟩ := returned call
  iterate 6 obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  have same : m = final := by
    split at enter
    · exact (Prod.mk.inj (Result.ok_injective enter)).1
    obtain ⟨_,_,enter⟩ := returned enter
    exact (Prod.mk.inj (Result.ok_injective enter)).1
  subst final
  exact ⟨x,b,c,large,init,cap,load,guard,check⟩

end RootClock

theorem source_meter (g : graph.Graph) (p : budget.Policy) :
    ∃ m, RootClock g p false m ∧ m.cancel_at = p.cancel_at ∧
      (m.failure = some .Cancelled ↔ p.cancel_at = some 0#usize) := by
  obtain ⟨m,clock⟩ := RootClock.total g p false
  refine ⟨m,clock,clock.result.2.2.1,?_⟩
  rw [clock.result.1]
  unfold rootStop
  split_ifs <;> simp_all

theorem source_initial_stop {g : graph.Graph} {p : budget.Policy} {m : budget.Meter}
    (clock : RootClock g p false m) : m.failure = rootStop g p false :=
  clock.result.1

end RustM4.Configured
