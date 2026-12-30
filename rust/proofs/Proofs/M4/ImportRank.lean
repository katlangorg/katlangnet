import Proofs.M4.ImportFetch

/-! Termination measure for the loader. Every new group of tasks
costs a request. Without a request, consuming the next task must
leave its tail unchanged. This works even for an empty child. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

def remaining (l : Loader) := l.limits.count.val - l.state.requests.val.length

def rank (l : Loader) (todo : List Step) := remaining l * (Usize.max + 1) + todo.length

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports} {r : Request}
  {room : Room} {units ids : List graph.Unit} {todo tasks : List Step}

theorem paid_request {v : Requests} {url : graph.Name}
    (room : l.state.requests.val.length < l.limits.count.val)
    (log : v.val = l.state.requests.val ++ [url]) :
    remaining (sent l v) < remaining l := by
  simp only [remaining,sent,log,List.length_append,List.length_singleton]
  omega

theorem Reply.allowance {text}
    (step : Reply l g n r room text units todo k h out ids tasks) :
    remaining k = remaining l := by
  cases step with
  | entered _ _ _ _ _ _ _ _ state => rw [state]; rfl
  | _ => rfl

theorem Answer.allowance {resp} (step : Answer l g n r room units todo resp k h out ids tasks) :
    remaining k = remaining l := by
  cases step with
  | source reply => exact reply.allowance
  | _ => rfl

theorem fewer (paid : remaining k < remaining l) (stack : Stack k.work tasks)
    (x : Step) (todo : List Step) : rank k tasks < rank l (x::todo) := by
  have within : tasks.length ≤ Usize.max := by
    rw [← RustM3.Slots.size stack]
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt k.work.cursor.hBounds
  have le := Nat.mul_le_mul_right (Usize.max + 1) (show (remaining k).succ ≤ remaining l from paid)
  rw [Nat.succ_mul] at le
  unfold rank
  omega

theorem Fetch.falls {item} (step : Fetch l g n r item units todo k h out ids tasks)
    (stack : Stack k.work tasks) (x : Step) : rank k tasks < rank l (x::todo) := by
  cases step with
  | request _ room _ log answer =>
    exact fewer (answer.allowance.trans_lt (paid_request room log)) stack x todo
  | _ => simp [rank,remaining,missing]

end RustM4.SourceImage.Imported
