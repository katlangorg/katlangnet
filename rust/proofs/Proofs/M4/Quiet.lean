import Proofs.M4.Queue
import Proofs.M4.Route
import Proofs.Notices

/-! No-request traces for skipped loading. The syntax flag is captured
from the actual parser's untruncated history. The guard is independent
of the profile, the current report counts and all subsequent errors. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

theorem one {l : Loader} {g n inputs c load l' g' n'}
    (cold : Cold l) (skip : l.state.syntax_blocked = true ∨
      (modules.discover.Load.branch load).isSome = true)
    (h : modules.acquire.Loader.visit l g n inputs c load = .ok (l',g',n')) :
    Cold l' ∧ l'.work = l.work ∧ Quiet l.state l'.state [load] := by
  cases mark : load.branch with
  | none =>
    have no := skip.resolve_right (by simp [mark])
    rw [blocked cold no mark h]
    exact ⟨cold,rfl,by simp [Quiet,Deferred,mark]⟩
  | some body =>
    obtain ⟨d,rfl⟩ := pending mark h
    exact ⟨cold,rfl,by simp [Quiet,Deferred,mark]⟩

private theorem join {a b d : State} {x : Load} {xs : List Load}
    (h : Quiet a b [x]) (rest : Quiet b d xs) : Quiet a d (x::xs) := by
  obtain ⟨r,s,p,c,e,flag,pub,agg,miss⟩ := h
  obtain ⟨r',s',p',c',e',flag',pub',agg',miss'⟩ := rest
  refine ⟨r'.trans r,s'.trans s,p'.trans p,c'.trans c,e'.trans e,flag'.trans flag,
    pub'.trans pub,agg'.trans agg,?_⟩
  simp [miss',miss,Deferred,Bool.or_assoc]

private theorem execute_loop {l : Loader} {c : Context} {xs : List Load} {g n inputs}
    {d cap profile limits targets active cached work state j g' n'}
    (cold : Cold l) (live : l.state.cancelled = false)
    (stack : Stack l.work (visits c xs)) (skip : l.state.syntax_blocked = true ∨ Deferred xs)
    (run : modules.acquire.Loader.execute_loop l g n inputs =
      .ok (d,cap,profile,limits,targets,active,cached,work,state,j,g',n')) :
    Quiet l.state state xs := by
  induction xs generalizing l g n with
  | nil =>
    rw [modules.acquire.Loader.execute_loop,Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    simp [Quiet,Deferred]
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
    exact join same (ih cold' active' rest skip' run)

theorem execute {l : Loader} {c : Context} {xs : List Load} {g n inputs l' g' n'}
    (cold : Cold l) (live : l.state.cancelled = false)
    (stack : Stack l.work (visits c xs)) (skip : l.state.syntax_blocked = true ∨ Deferred xs)
    (run : modules.acquire.Loader.execute l g n inputs = .ok (l',g',n')) :
    Quiet l.state l'.state xs := by
  rw [modules.acquire.Loader.execute] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact execute_loop cold live stack skip loop

theorem unselected {l : Loader} {c : Context} {xs : List Load} {g n inputs l' g' n'}
    (cold : Cold l) (live : l.state.cancelled = false) (clean : l.state.missing = false)
    (stack : Stack l.work (visits c xs)) (waiting : Deferred xs = true)
    (run : modules.acquire.Loader.execute l g n inputs = .ok (l',g',n')) :
    l'.state.requests = l.state.requests ∧ l'.state.missing = false := by
  obtain ⟨requests,_,_,_,_,_,_,_,missing⟩ := execute cold live stack (.inr waiting) run
  exact ⟨requests,by simp [missing,clean,waiting]⟩

private theorem noLoad {a b : State} {xs : List Load}
    (prior : Skipped a true) (h : Quiet a b xs) : Skipped b true := by
  obtain ⟨r,s,p,c,_,flag,_,_,_⟩ := h
  simpa [Skipped,r,s,p,c,flag] using prior

theorem stopped {g root prelude settings inputs n m g' n'}
    (h : modules.acquire.load g root prelude settings inputs n = .ok (m,g',n'))
    (condition : settings.blocked = true ∨ inputs = none) :
    Skipped m settings.blocked := by
  unfold modules.acquire.load at h
  cases inputs with
  | none =>
    simp only [modules.source.Modules.new,bind_ok] at h
    obtain ⟨⟨_,_⟩,_,h⟩ := returned h
    cases Result.ok_injective h
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | some table =>
    have bad : settings.blocked = true := condition.resolve_right (by simp)
    obtain ⟨⟨l,a⟩,new,h⟩ := returned h
    obtain ⟨cold,empty,before,_,_⟩ := initial new
    rw [bad] at before ⊢
    cases root with
    | none =>
      cases Result.ok_injective h
      exact before
    | some id =>
      obtain ⟨v,disc,h⟩ := returned h
      obtain ⟨⟨u,arena,notes⟩,run,h⟩ := returned h
      cases Result.ok_injective h
      obtain ⟨xs,_,stack,same⟩ := discovered empty disc
      have status : v.state = l.state := by rw [same]
      have prev : Skipped v.state true := by rwa [status]
      have frozen : Cold v := by rw [same];exact cold
      exact noLoad prev (execute frozen prev.2.2.2.2 stack (.inl prev.2.2.2.1) run)

theorem skip_from_parser {t d p ops policy inputs l}
    (run : acquire t d p ops policy inputs = .ok l)
    {early : List diagnostics.Diagnostic} {cap : Nat}
    (history : RustM3.Retains d.diagnostics early cap)
    (skip : early.any RustM3.errorBit = true ∨ inputs = none) :
    Skipped l.modules (early.any RustM3.errorBit) := by
  rw [acquire] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  rw [RustM3.blocking _ history,bind_ok] at run
  obtain ⟨⟨m,_,_⟩,load,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact stopped load skip

end RustM4.Loading
