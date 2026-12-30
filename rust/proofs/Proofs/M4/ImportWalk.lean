import Proofs.M4.ImportEnd

/-! Initial scan, scheduling and execution for a supplied table.
The loop invariant is over real production states. At an interrupted
walk the last logical state still has the task discarded by the pop. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

def top : Context := ⟨0#usize,0#usize,0#usize⟩

abbrev Post := modules.source.Modules → graph.Graph → Prop

structure Plan (table : modules.source.Inputs) (post : Post) (l : Loader)
    (g : graph.Graph) (n : reports.Reports) (tasks : List Step) (P : Rule) : Prop where
  initial : ∀ w, Stack w tasks → P {l with work := w} g n tasks
  step : Next table P
  ordinary : ∀ k h out, P k h out [] → post k.state h
  interrupted : ∀ k h out x rest, P k h out (x::rest) →
    k.state.cancelled = true → post k.state h

def Ready (table : modules.source.Inputs) (post : Post) (l : Loader)
    (g : graph.Graph) (root : graph.Instance) (n : reports.Reports) :=
  ∃ xs : Sites, modules.discover.sites g l.directive (start root) = .ok xs ∧
    ∃ P, Plan table post l g n (Loading.visits top xs.val) P

variable {table : modules.source.Inputs} {v g : graph.Graph} {l : Loader}
  {p : prelude.Prelude} {cfg : Settings} {root : graph.Instance} {n : reports.Reports} {post : Post}

theorem walk (init : Loader.new v cfg table = .ok (l,g)) (empty : Stack l.work [])
    (ready : Ready table post l g root n) :
    ∃ m b out, modules.acquire.load v (some root) p cfg (some table) n = .ok (m,b,out) ∧
      post m b := by
  obtain ⟨xs,scan,P,plan⟩ := ready
  obtain ⟨w,run,stack⟩ := Loading.schedule empty top scan (by simp)
  rw [List.append_nil] at stack
  obtain ⟨k,h,out,call,final⟩ := execute plan.step (plan.initial w stack) stack
  unfold top at run
  unfold start at run
  refine ⟨k.state,h,out,?_,?_⟩
  · simp only [modules.acquire.load,init,run,call,bind_ok,uncurry_apply_pair]
  cases final with
  | empty state _ => exact plan.ordinary _ _ _ state
  | cancelled state cancel _ _ =>
    have safe := plan.interrupted _ _ _ _ _ state cancel
    exact safe

theorem no_tasks (scan : ∃ xs : Sites, modules.discover.sites g l.directive (start root) = .ok xs ∧
      xs.val = []) (done : post l.state g) : Ready table post l g root n := by
  obtain ⟨xs,found,none⟩ := scan
  refine ⟨xs,found,fun k h _ tasks => tasks = [] ∧ post k.state h,?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨by simp [Loading.visits,none],done⟩
  · intro _ _ _ _ _ state
    cases state.1
  · exact fun _ _ _ state => state.2
  exact fun _ _ _ _ _ state _ => state.2

end RustM4.SourceImage.Imported
