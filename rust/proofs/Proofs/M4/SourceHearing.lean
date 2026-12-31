import Proofs.M4.SourceClauseJudge

/-! A failed load goes straight to the refund. A clean one must
first finish compilation, but still need not pass the publication
test. Only a published analysis with a root requires a graph check. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source RustM3.Projection Configured

def offer (a : Analysis) : Analysis :=
  {a with modules := {a.modules with published := true}}

def Refundable (a : Analysis) (mark : Attempt) (spreads : Bool) (i : graph.Instance) :=
  ∀ m, Modules.refund {a.modules with published := false} mark = .ok m →
    Renewal {a with modules := m} mark spreads i

/-- At the root, only the attached graph is checked. Without a root
the analysis still has no verdict, so it must be withdrawn. -/
def Prepared (a input : Analysis) (original : graph.Instance) (mark : Attempt)
    (spreads : Bool) (r : materialization.Request) (i : graph.Instance) :=
  (¬Eligible a → Refundable a mark spreads i) ∧
  (Eligible a →
    (a.root = none → Renewal (offer a) mark spreads i) ∧
    ∀ root, a.root = some root →
      (∃ family, a.program.bodies.val[r.place.family.val]? = some family) ∧
      ∀ g, materialization.attach a.program r.place i = .ok g →
        Recheck (offer a) input original mark spreads r i root g)

private theorem ready {a input : Analysis} {original : graph.Instance} {mark : Attempt}
    {spreads : Bool} {r : materialization.Request} {i : graph.Instance}
    (unset : a.admission = none)
    (ok : Prepared a input original mark spreads r i) :
    Hearing (fun z => Views input z original) mark spreads r i a := by
  refine ⟨fun enabled => ?_,ok.1⟩
  obtain ⟨unrooted,rooted⟩ := ok.2 enabled
  change ∃ b, materialization.judge (offer a) r i = .ok b ∧
    Disposition (fun z => Views input z original) mark spreads i b
  cases eq : a.root with
  | none =>
    have call : materialization.judge (offer a) r i = .ok (offer a) := by
      unfold materialization.judge
      have none : (offer a).root = none := eq
      rw [none]
    exact ⟨_,call,fun h => by change a.admission = _ at h; simp [unset] at h,
      fun _ => unrooted eq⟩
  | some root =>
    obtain ⟨⟨_,read⟩,check⟩ := rooted root eq
    exact at_family (a := offer a) eq read check

theorem resume_after_load {input a b c : Analysis} {r : materialization.Request}
    {item : PendingBody} {i : graph.Instance} {table : Inputs}
    (origin : Origin input.document i a)
    (copy : materialization.copied a r.item = .ok (item,b))
    (load : materialization.load b r item table = .ok c)
    (compile : c.reports.errors = 0#usize → c.provisional = false → c.meter.failure = none →
      ∃ z, materialization.compile c item r.place = .ok z ∧
        Prepared z input i (checkpoint a.modules r.item.owner) a.facts.spreads r item.body)
    (early : ¬(c.reports.errors = 0#usize ∧ c.provisional = false ∧ c.meter.failure = none) →
      Refundable c (checkpoint a.modules r.item.owner) a.facts.spreads item.body) :
    Resume (fun z => Views input z i) r table a := by
  refine ⟨item,b,c,copy,load,?_,?_⟩
  · rintro ⟨clean,final,paid⟩
    obtain ⟨z,run,ok⟩ := compile clean final paid
    exact ⟨z,run,ready (compiled (loaded (copied origin copy) load) run).2.2 ok⟩
  intro failed
  refine ⟨fun yes => ?_,fun _ => early failed⟩
  exact (failed ⟨UScalar.eq_of_val_eq yes.2.2.1,yes.2.1,yes.2.2.2.2.1⟩).elim

end RustM4.Clauses
