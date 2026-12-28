import Proofs.M4.AppendGroup
import Proofs.M4.Waiting
import Proofs.M4.ComponentCycle
import Proofs.M4.ChargeSearch

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {h : Table} {d : Domain} {a : Assignment} {s base : Reading} {decode : Decode}
variable {sys : signature.System} {prior : List Key} {atKey : Home} {i : Usize} {ready : Ready}
variable {env : scope.Scopes} {g : graph.Graph} {p : Groups} {m : budget.Meter}

/-- An isolated evaluation assumption for a *single* component. The
group may take a recursive gate or the acyclic route. A stop during its
evaluation needs no interpretation. -/
structure PerGroup (h : Table) (d : Domain) (sys : signature.System) (env : scope.Scopes)
    (ready : Ready) (decode : Decode) (a : Assignment) (base : Reading) (atKey : Home) : Prop where
  patterns : ∀ {g s}, ready g s → ExternalLists g sys
  waiting : ∀ {g s t ks b}, ready g s → Waiting s t ks b → ready g t
  run : ∀ {g s t prior} {i : Usize} {x : Block} {m : budget.Meter}, ready g s →
    Sweep h d decode a base s prior → Earlier sys d base atKey i.val prior x.val →
    x.val.any (delayed g s sys atKey i) = false → Waiting s t x.val false → m.failure = none →
    ∃ u h' b, signature.rounds.Reading.component t g env sys (alloc.vec.Vec.deref x)
        (cyclic sys t.classes.val x.val) m = .ok (u,h',b) ∧
      (b.failure = none → ready h' u ∧ Evaluated h decode a t u x.val)

abbrev classifyNext (s : Reading) (g : graph.Graph) (env : scope.Scopes)
    (sys : signature.System) (p : Groups) (i : Usize) (x : Block) (m : budget.Meter) :
    Result (Reading × graph.Graph × budget.Meter) := do
  let keys := alloc.vec.Vec.deref x
  let (wait,t) ← signature.rounds.Reading.wait_for_guards s g sys p i keys
  if wait then .ok (t,g,m)
  else
    let recurs ← signature.rounds.has_internal sys keys (alloc.vec.Vec.deref t.classes)
    signature.rounds.Reading.component t g env sys keys recurs m

theorem next_group (index : Ownership.Aligned p.owners) (addr : Located p atKey)
    (policy : PerGroup h d sys env ready decode a base atKey)
    (marked : List.Forall₂ (Value base) d.links.val a.values.val)
    (valid : ready g s) (sweep : Sweep h d decode a base s prior)
    {x : Block} (plan : Earlier sys d base atKey i.val prior x.val) (clean : m.failure = none) :
    ∃ u g' clock, classifyNext s g env sys p i x m = .ok (u,g',clock) ∧
      (clock.failure = none → ready g' u ∧ Sweep h d decode a base u (prior ++ x.val)) := by
  have within : ∀ k ∈ x.val, k.val < s.waiting.val.length :=
    fun k mem => sweep.size.slots k (plan.inside k mem)
  obtain ⟨t,check,out⟩ := wait_for_guards (ks := alloc.vec.Vec.deref x) (sys := sys)
    (s := s) (i := i) index addr (policy.patterns valid) (by simpa using plan.localRows) (by simpa using within)
  have finish := fun done => clear_guards (g := g) (i := i) plan marked done sweep
  simp only [show (alloc.vec.Vec.deref x).val = x.val from by simp] at out check
  have ready' := policy.waiting valid out
  rw [classifyNext,check,bind_ok]
  cases choice : x.val.any (delayed g s sys atKey i) with
  | true =>
    rw [choice] at out finish
    exact ⟨t,g,m,rfl,fun _ => ⟨ready',append_group (i := i) plan sweep out finish (ignored out)⟩⟩
  | false =>
    rw [choice] at out finish
    obtain ⟨u,h',b,call,result⟩ := policy.run (x := x) (i := i) valid sweep plan choice out clean
    have test := has_internal (sys := sys) (xs := alloc.vec.Vec.deref x)
      (by simpa using plan.localRows) (alloc.vec.Vec.deref t.classes)
    simp at test
    refine ⟨u,h',b,by simp [test,call],fun ok => ?_⟩
    exact ⟨(result ok).1,append_group (i := i) plan sweep out finish (result ok).2⟩

end RustM4.Support
