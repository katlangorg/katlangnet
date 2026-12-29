import Proofs.M4.FlagWrites
import Proofs.M4.Rowless

/-! Skipping requests does not discard the deferred-body writes.
Read the graph and the appended log from the same loader steps. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Loading

def Changes (start g : graph.Graph) (a : State) (h : graph.Graph) (b : State) : Prop :=
  ∃ ps, b.deferred.val = a.deferred.val ++ ps ∧ Flags g ps h ∧
    ∀ x ∈ ps, ¬ Rowless start x.body

variable {origin : graph.Graph}

theorem Changes.join {g a h b v m} (first : Changes origin g a h b) (last : Changes origin h b v m) :
    Changes origin g a v m := by
  obtain ⟨xs,start,one,left⟩ := first
  obtain ⟨ys,final,two,right⟩ := last
  refine ⟨xs ++ ys,by rw [final,start,List.append_assoc],one.join two,?_⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (left x) (right x)

theorem visit_flags {l : Loader} {g n inputs c load l' g' n'}
    (cold : Cold l) (skip : l.state.syntax_blocked = true ∨
      (modules.discover.Load.branch load).isSome = true)
    (write : Writable origin load.branch)
    (step : modules.acquire.Loader.visit l g n inputs c load = .ok (l',g',n')) :
    Changes origin g l.state g' l'.state := by
  cases mark : load.branch with
  | none =>
    have no := skip.resolve_right (by simp [mark])
    obtain ⟨same,rfl⟩ := blocked_graph cold no mark step
    rw [same]
    exact ⟨[],(List.append_nil _).symm,.none,by simp⟩
  | some body =>
    obtain ⟨ps,log,record,onlyBody⟩ := flag_write (postponed mark step)
    refine ⟨ps,log,record,?_⟩
    intro x mem
    rw [onlyBody x mem]
    exact write body mark

private theorem writes {l : Loader} {c : Context} {xs : List Load} {g n inputs}
    {d cap profile limits targets active cached work state j g' n'}
    (cold : Cold l) (live : l.state.cancelled = false)
    (stack : Stack l.work (visits c xs)) (skip : l.state.syntax_blocked = true ∨ Deferred xs)
    (safe : WritableSites origin xs)
    (run : modules.acquire.Loader.execute_loop l g n inputs =
      .ok (d,cap,profile,limits,targets,active,cached,work,state,j,g',n')) :
    Changes origin g l.state g' state := by
  induction xs generalizing l g n with
  | nil =>
    rw [modules.acquire.Loader.execute_loop,Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],(List.append_nil _).symm,.none,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,pop,tail⟩ := Stack.pop (xs := visits c xs)
      (x := modules.acquire.Step.Visit c x) stack
    rw [modules.acquire.Loader.execute_loop,pop,bind_ok] at run
    simp only [live,Bool.false_eq_true,ite_false,modules.acquire.Loader.step] at run
    obtain ⟨⟨mid,arena,notes⟩,step,run⟩ := returned run
    have split : l.state.syntax_blocked = true ∨ (x.branch.isSome = true ∧ Deferred xs) := by
      simpa [Deferred] using skip
    obtain ⟨cold',work',one'⟩ := one (l := {l with work := p}) cold
      (split.imp_right And.left) step
    have same : Quiet l.state mid.state [x] := one'
    have active' : mid.state.cancelled = false := same.2.2.2.1.trans live
    have skip' : mid.state.syntax_blocked = true ∨ Deferred xs := by
      rw [same.2.2.2.2.2.1]
      exact split.imp_right And.right
    have rest : Stack mid.work (visits c xs) := by rw [work']; exact tail
    exact (visit_flags (l := {l with work := p}) cold (split.imp_right And.left)
      (safe _ (List.mem_cons_self ..)) step).join
      (ih cold' active' rest skip' (fun y mem => safe y (List.mem_cons_of_mem _ mem)) run)

theorem quiet_walk {l : Loader} {c : Context} {xs : List Load} {g n inputs l' g' n'}
    (cold : Cold l) (live : l.state.cancelled = false)
    (stack : Stack l.work (visits c xs)) (skip : l.state.syntax_blocked = true ∨ Deferred xs)
    (safe : WritableSites origin xs)
    (run : modules.acquire.Loader.execute l g n inputs = .ok (l',g',n')) :
    Quiet l.state l'.state xs ∧ Changes origin g l.state g' l'.state := by
  refine ⟨execute cold live stack skip run,?_⟩
  rw [modules.acquire.Loader.execute] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact writes cold live stack skip safe loop

end RustM4.SourceImage
