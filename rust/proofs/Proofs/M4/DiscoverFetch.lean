import Proofs.M4.DiscoverResponse

/-! A fresh fetch can insert many visits at once. The loader
preserves the graph reserve and the work stack reserve together,
including on all early responses and cancellation. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Imported modules.acquire

structure Reserve (price : Nat) (l : Loader) (g : graph.Graph) (tasks : List Step) : Prop where
  graph : Capacity g (spare price l)
  stack : tasks.length + spare price l ≤ Usize.max

def ChildrenOf (l : Loader) (g : graph.Graph) (r : Request) (item : Resource) :=
  r.context.depth.val < l.limits.depth.val →
    l.state.requests.val.length < l.limits.count.val →
      ∀ room, Loading.nested l.profile r (some room) →
        ∀ text, item.response = .Source text →
          ∀ v : Requests, v.val = l.state.requests.val ++ [r.target.url] →
            Regions (sent l v) g r room text

variable {l k : Loader} {g h : graph.Graph} {r : Request} {room : Room}
  {price : Nat} {item : Resource} {units ids : List graph.Unit}
  {x : Step} {todo tasks : List Step} {n out : reports.Reports}

theorem Reserve.fetch_room (before : Reserve price l g (x :: todo))
    (rate : Rate price) (cost : ScanRate price) (ranges : ChildrenOf l g r item) :
    FetchRoom l g r item todo := by
  apply fetch_space rate before.graph
  intro depth count room nest text resp v log
  apply child_space rate cost _ _ (ranges depth count room nest text resp v log)
  · rw [sent_cost count log]
    exact before.graph
  rw [sent_cost count log]
  exact before.stack

private theorem next_tasks {resp}
    (call : Answer l g n r room units todo resp k h out ids tasks)
    (rate : Rate price) (cost : ScanRate price) (cap : Capacity g (spare price l + 296))
    (ranges : ∀ text, resp = .Source text → Regions l g r room text) :
    tasks.length + spare price k ≤ (todo.length + 1 + (spare price l + 296) : Nat) := by
  cases call with
  | cancelled | failed => change todo.length + spare price l ≤ _; omega
  | source reply =>
    cases reply with
    | length | aggregate => change todo.length + spare price l ≤ _; omega
    | invalid entry _ _ | deep entry _ _ _ _ =>
      have := entry.cost price
      simp only [missing,spare,remaining] at this ⊢
      omega
    | entered entry clean fits put _ _ _ scan state =>
      obtain ⟨_,read,len⟩ := child_scan entry clean put
        (ranges _ rfl _ _ entry clean fits _ _ _ _ put) rate cost cap
      cases Result.ok_injective (read.symm.trans scan)
      rw [state]
      simp only [Loading.visits,List.length_append,List.length_map,List.length_cons]
      simp only [entered,replace,spare,remaining] at len ⊢
      omega

theorem Reserve.task_bound (before : Reserve price l g (x :: todo))
    (rate : Rate price) (cost : ScanRate price) (ranges : ChildrenOf l g r item)
    (call : Fetch l g n r item units todo k h out ids tasks) :
    tasks.length + spare price k ≤ (x :: todo).length + spare price l := by
  rw [List.length_cons]
  cases call with
  | request depth count nest log answer =>
    have low := next_tasks answer rate cost (by rw [sent_cost count log];exact before.graph)
      (fun text resp => ranges depth count _ nest text resp _ log)
    rw [sent_cost count log] at low
    exact low
  | _ => change todo.length + spare price l ≤ _; omega

theorem Reserve.after_fetch (before : Reserve price l g (x :: todo))
    (rate : Rate price) (cost : ScanRate price) (ranges : ChildrenOf l g r item)
    (call : Fetch l g n r item units todo k h out ids tasks) :
    Reserve price k h tasks := by
  exact ⟨call.funds rate before.graph,
    (before.task_bound rate cost ranges call).trans before.stack⟩

end RustM4.SourceImage.Discovery
