import Relations.M4.Host

/-! A submission is what the public host interface can build. A trace
records only actual API calls. The list records registration order, including
two separate registrations of the very same scope. There is no precondition
on the values of handles in the arguments to the builder. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel

/-- All the public operations which can change a submission. The number
constructor and the span and head constructors have no builder argument. -/
inductive Built : host.Submission → List host.Level → Prop where
  | start {s} : host.submission = .ok s → Built s []
  | name {s levels n s' id} : Built s levels →
    host.Submission.name s n = .ok (id,s') → Built s' levels
  | expr {s levels e loc s' id} : Built s levels →
    host.Submission.expression s e loc = .ok (id,s') → Built s' levels
  | rows {s levels rows s' id} : Built s levels →
    host.Submission.rows s rows = .ok (id,s') → Built s' levels
  | patterns {s levels ps s' id} : Built s levels →
    host.Submission.patterns s ps = .ok (id,s') → Built s' levels
  | level {s levels x s' id} : Built s levels →
    host.Submission.level s x = .ok (id,s') → Built s' (levels ++ [x])
  | named {s levels x names s' id} : Built s levels →
    host.Submission.level_with_parameters s x names = .ok (id,s') →
    Built s' (levels ++ [x])
  | builtin {s levels b s' id} : Built s levels →
    host.Submission.builtin s b = .ok (id,s') → Built s' levels
  | algorithm {s levels a s' id} : Built s levels →
    host.Submission.algorithm s a = .ok (id,s') → Built s' levels

end RustM4.Host
