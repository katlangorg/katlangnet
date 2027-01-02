import Proofs.M4.NoticePrepared
import Proofs.M4.NoticePasses
import Proofs.M4.SourceEvidenceClock

/-! The two points at which the solver hands a graph to the rewrite.
Only the written signature directory is required. The initial operation
and an interrupted operation can hand over different graphs. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

def Recovery (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (map : overlay.Map)
    (sel : signature.Selection) (exit : budget.Meter) : Prop :=
  ∀ m h choice charged, budget.Meter.apart exit = .ok m →
    signature.prepare_rewrite g s f map sel m = .ok (h,choice,charged) →
    charged.failure = none → Heads h s

def Directories (a : Analysis) : Prop :=
  ∀ s f layers clock start g map picked charge sel,
    «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter =
      .ok (s,f,layers,clock) →
    overlay.Map.extend a.map a.program = .ok start →
    (if core.option.Option.is_none clock.failure then do
      let (u,h) ← overlay.Map.detect start a.program f s
      Result.ok (h,u)
    else Result.ok (a.program,start)) = .ok (g,map) →
    (if core.option.Option.is_none a.structural then do
      let (h,k,v) ← signature.complete g s f map a.selection clock
      Result.ok (h,v,k)
    else Result.ok (g,clock,a.selection)) = .ok (picked,charge,sel) →
    Heads picked s ∧
      ∀ r h u exit, rewrite.apply picked map s f sel charge = .ok (r,h,u,exit) →
        Heads h s → sel.interrupted.isSome = true → Recovery h s f u sel exit

private theorem recovered {a b : Analysis} (prior : Backed a.scopes a.rewrites)
    (heads : Recovery a.program a.scopes a.facts a.map a.selection a.meter)
    (call : report_prefix a = .ok b) : Backed b.scopes b.rewrites := by
  rw [report_prefix] at call
  obtain ⟨_,apart,call⟩ := returned call
  obtain ⟨⟨_,_,charged⟩,solve,call⟩ := returned call
  obtain ⟨⟨_,why⟩,result,call⟩ := returned call
  have same : why = charged.failure := by
    cases failure : charged.failure with
    | none =>
      rw [failure] at result
      cases Result.ok_injective result
      rfl
    | some stop =>
      rw [failure] at result
      obtain ⟨_,_,result⟩ := returned result
      cases Result.ok_injective result
      rfl
  subst why
  simp only [uncurry_apply_pair] at call
  split at call
  · rename_i ok
    have ready := heads _ _ _ _ apart solve (by simpa [core.option.Option.is_none] using ok)
    obtain ⟨⟨_,_,_,_⟩,step,call⟩ := returned call
    have valid := (Flow.prepared ready prior step).2
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact valid
    cases Result.ok_injective call
    exact valid
  cases Result.ok_injective call
  exact prior

set_option maxHeartbeats 1300000 in
theorem resolved {a root b} (heads : Directories a) (call : resolve a root = .ok b) :
    Backed b.scopes b.rewrites := by
  rw [resolve] at call
  obtain ⟨⟨s,f,_,_⟩,settle,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,extend,call⟩ := returned call
  obtain ⟨⟨_,_⟩,det,call⟩ := returned call
  obtain ⟨⟨_,_,sel⟩,choice,call⟩ := returned call
  obtain ⟨ready,recheck⟩ := heads _ _ _ _ _ _ _ _ _ _ settle extend det choice
  obtain ⟨⟨r,raw,v,exit⟩,write,call⟩ := returned call
  obtain ⟨form,valid⟩ := Flow.applied ready write
  have prefixHeads := recheck _ _ _ _ write form
  obtain ⟨⟨raw',exit',v',_,saved⟩,detection,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have actual : raw' = raw ∧ budget.Meter.apart exit' = budget.Meter.apart exit ∧
      v' = v ∧ saved = r := by
    split at detection
    · obtain ⟨_,_,detection⟩ := returned detection
      obtain ⟨⟨_,_,_⟩,reports,detection⟩ := returned detection
      cases Result.ok_injective detection
      split at reports
      · obtain ⟨⟨_,_⟩,step,reports⟩ := returned reports
        cases Result.ok_injective reports
        obtain ⟨_,_,_,_,change⟩ := Configured.EvidenceClock.source_evidence_detection step
        refine ⟨rfl,?_,rfl,rfl⟩
        rw [change]
        rfl
      cases Result.ok_injective reports
      exact ⟨rfl,rfl,rfl,rfl⟩
    cases Result.ok_injective detection
    exact ⟨rfl,rfl,rfl,rfl⟩
  rcases actual with ⟨p1,p2,p3,p4⟩
  subst raw' v' saved
  have later : sel.interrupted.isSome = true → Recovery raw s f v sel exit' := by
    intro halted m h choice charged apart
    exact prefixHeads halted m h choice charged (p2.symm.trans apart)
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact valid
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact valid
  all_goals
    split at call
    · rename_i interrupted
      obtain ⟨_,again,call⟩ := returned call
      cases Result.ok_injective call
      have keep := recovered (call := again) valid (later interrupted)
      exact keep
    cases Result.ok_injective call
    exact valid

theorem counted {l} (heads : ∀ a root, katlang_kernel.begin l = .ok (a,none,root) →
    Directories a) : Pass.CountedAt l := by
  intro a root r init run
  exact (resolved (heads _ _ init) run).1.census

end RustM4.Reporting.Forward
