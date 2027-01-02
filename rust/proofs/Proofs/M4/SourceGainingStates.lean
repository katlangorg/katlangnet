import Generated.KatlangKernel
import Proofs.M4.SourceScheduledReportsGain

/-! What the questions of the detection reports need of their evidence. Evidence uses a separate meter. Its first failure ends the walk without
justifying a positive answer. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel
open SourceScheduledReports (Asked)

/-- The evidence of an operation with the meter `z` answers every question about stored bodies and
names and can answer the next one. It can only stop at the limits of `z`. -/
structure Settling (g p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (z : budget.Meter)
    (Fit : katlang_kernel.«structure».gain.Gains → Prop) : Prop where
  new : ∃ x, katlang_kernel.«structure».gain.Gains.new z = .ok x ∧ Fit x
  free : ∀ x, Fit x → ∀ needs : Slice «structure».gain.Check, (∀ c ∈ needs.val, Asked g c) →
    ∃ b e u, katlang_kernel.«structure».gain.Evidence.settle x.free p s f x.uses false needs = .ok (b,e,u) ∧
      Fit {x with free := e, uses := u}
  behind : ∀ x, Fit x → ∀ needs : Slice «structure».gain.Check, (∀ c ∈ needs.val, Asked g c) →
    ∃ b e u, katlang_kernel.«structure».gain.Evidence.settle x.behind p s f x.uses true needs = .ok (b,e,u) ∧
      Fit {x with behind := e, uses := u}
  limits : ∀ x, Fit x → ∀ stop, x.uses.meter.failure = some stop →
    stop = .Work z.max_work ∨ stop = .Storage z.max_storage

end RustM4.Configured.SourceGaining
