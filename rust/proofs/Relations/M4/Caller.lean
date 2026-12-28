import Relations.M4.SubmissionRecord

/-! Only the call observations mention builder functions. The record
describing the contents and the domain bound are separate definitions. -/

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

inductive Call (s : host.Submission) : Request → Usize → host.Submission → Prop where
  | word {text id t} : host.Submission.name s text = .ok (id,t) →
    Call s (.word text) id t
  | expression {e span id t} : host.Submission.expression s e span = .ok (id,t) →
    Call s (.expression e span) id t
  | rows {xs id t} : host.Submission.rows s xs = .ok (id,t) →
    Call s (.rows xs) id t
  | patterns {xs id t} : host.Submission.patterns s xs = .ok (id,t) →
    Call s (.patterns xs) id t
  | level {l id t} : host.Submission.level s l = .ok (id,t) →
    Call s (.level l) id t
  | named {l names id t} : host.Submission.level_with_parameters s l names = .ok (id,t) →
    Call s (.named l names) id t
  | builtin {b id t} : host.Submission.builtin s b = .ok (id,t) →
    Call s (.builtin b) id t
  | algorithm {a id t} : host.Submission.algorithm s a = .ok (id,t) →
    Call s (.algorithm a) id t

inductive Calls : List Request → List Usize → host.Submission → Prop where
  | start {s} : host.submission = .ok s → Calls [] [] s
  | next {qs ids s q id t} : Calls qs ids s → Call s q id t →
    Calls (qs ++ [q]) (ids ++ [id]) t

end RustM4.Host.Input
