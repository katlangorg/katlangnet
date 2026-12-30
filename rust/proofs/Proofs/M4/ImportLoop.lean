import Proofs.M4.ImportRank

/-! The production loop pops before testing cancellation. On that
route the result carries the shorter physical stack, while every
other field is the one at the preceding step boundary. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

abbrev Rule := Loader → graph.Graph → reports.Reports → List Step → Prop

def Next (inputs : modules.source.Inputs) (P : Rule) :=
  ∀ l g n x todo, P l g n (x::todo) → l.state.cancelled = false →
    ∀ p, walk.Pending.pop l.work = .ok (some x,p) → Stack p todo →
      ∃ k h out tasks, Loader.step {l with work := p} g n inputs x = .ok (k,h,out) ∧
        P k h out tasks ∧ Stack k.work tasks ∧ rank k tasks < rank l (x::todo)

inductive Ended (P : Rule) : Loader → graph.Graph → reports.Reports → Prop where
  | empty {l g n} : P l g n [] → Stack l.work [] → Ended P l g n
  | cancelled {l g n x todo p} : P l g n (x::todo) → l.state.cancelled = true →
      walk.Pending.pop l.work = .ok (some x,p) → Stack p todo → Ended P {l with work := p} g n

variable {inputs : modules.source.Inputs} {l : Loader} {g : graph.Graph} {n : reports.Reports}
  {todo : List Step} {P : Rule}

def fields (k : Loader) (h : graph.Graph) (out : reports.Reports) :=
  (k.directive,k.capacity,k.profile,k.limits,k.targets,k.active,k.cached,k.work,k.state,
    k.joining,h,out)

private theorem loop (progress : Next inputs P) (state : P l g n todo) (work : Stack l.work todo) :
    ∃ k h out, Loader.execute_loop l g n inputs = .ok (fields k h out) ∧ Ended P k h out := by
  generalize eq : rank l todo = m
  induction m using Nat.strongRecOn generalizing l g n todo with
  | ind m ih =>
    cases todo with
    | nil =>
      rw [Loader.execute_loop,Stack.nil work,bind_ok]
      exact ⟨l,g,n,rfl,.empty state work⟩
    | cons x todo =>
      obtain ⟨p,pop,tail⟩ := Stack.pop work
      rw [Loader.execute_loop,pop,bind_ok]
      cases cancel : l.state.cancelled with
      | true =>
        exact ⟨_,_,_,rfl,.cancelled state cancel pop tail⟩
      | false =>
        obtain ⟨k,h,out,tasks,run,after,ready,smaller⟩ :=
          progress l g n x todo state cancel p pop tail
        simp only [Bool.false_eq_true,ite_false,run,bind_ok,uncurry_apply_pair]
        exact ih _ (smaller.trans_eq eq) after ready rfl

theorem execute (progress : Next inputs P) (state : P l g n todo) (work : Stack l.work todo) :
    ∃ k h out, Loader.execute l g n inputs = .ok (k,h,out) ∧ Ended P k h out := by
  obtain ⟨k,h,out,run,finish⟩ := loop progress state work
  exact ⟨k,h,out,by rw [Loader.execute,run,bind_ok];rfl,finish⟩

end RustM4.SourceImage.Imported
