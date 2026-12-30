import Proofs.M4.ImportBlocked
import Proofs.M4.ImportAddress
import Proofs.M4.ImportWalk

/-! Termination with no eager request. Space in the deferred array
is reserved once per remaining site, even when several sites refer
to the same pending clause. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

structure Silent (c : Context) (l : Loader) (g : graph.Graph) (_n : reports.Reports)
    (tasks : List Step) : Prop where
  cold : Loading.Cold l
  index : Ownership.Aligned l.targets
  queue : ∃ xs : List modules.discover.Load, tasks = Loading.visits c xs ∧
    (l.state.syntax_blocked = true ∨ Loading.Deferred xs) ∧
    (∀ x ∈ xs, Address g x.branch) ∧ l.state.deferred.val.length + xs.length ≤ Usize.max

variable {l : Loader} {g : graph.Graph} {n : reports.Reports} {c : Context}
  {inputs : modules.source.Inputs} {xs : List modules.discover.Load}

private theorem silent_next : Next inputs (Silent c) := by
  intro l g n step todo state _ p _ tail
  obtain ⟨cold,index,xs,eq,skip,safe,room⟩ := state
  cases xs with
  | nil => cases eq
  | cons x xs =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have split : l.state.syntax_blocked = true ∨ (x.branch.isSome = true ∧ Loading.Deferred xs) := by
      simpa [Loading.Deferred] using skip
    simp only [List.length_cons] at room
    let a := {l with work := p}
    cases branch : x.branch with
    | none =>
      have stopped := split.resolve_right (by simp [branch])
      obtain ⟨out,run⟩ := blocked_visit (l := a) (g := g) (inputs := inputs) (c := c)
        (n := n) cold stopped index branch
      refine ⟨_,_,_,Loading.visits c xs,run,⟨cold,index,xs,rfl,.inl stopped,?_,?_⟩,tail,?_⟩
      · exact fun y mem => safe y (List.mem_cons_of_mem _ mem)
      · change l.state.deferred.val.length + xs.length ≤ Usize.max
        omega
      simp [rank,remaining,Loading.visits,missing,a]
    | some b =>
      obtain ⟨k,h,delay,len⟩ := postpone (l := a) (safe x (List.mem_cons_self ..) b branch)
        (by change l.state.deferred.val.length < _;omega) x c
      obtain ⟨out,run⟩ := delayed_visit branch delay inputs n
      obtain ⟨_,_,flags,_⟩ := flag_write delay
      have bodies := flags.fields.2.2.2.1
      obtain ⟨d,rfl⟩ := Loading.pending branch run
      refine ⟨_,_,_,Loading.visits c xs,run,⟨cold,index,xs,rfl,split.imp_right And.right,?_,?_⟩,tail,?_⟩
      · intro y mem q atSite
        rw [bodies]
        exact safe y (List.mem_cons_of_mem _ mem) q atSite
      · change d.val.length ≤ l.state.deferred.val.length + 1 at len
        change d.val.length + xs.length ≤ Usize.max
        omega
      simp [rank,remaining,Loading.visits,a]

theorem silent_run (cold : Loading.Cold l) (align : Ownership.Aligned l.targets)
    (stack : Stack l.work (Loading.visits c xs))
    (skip : l.state.syntax_blocked = true ∨ Loading.Deferred xs)
    (safe : ∀ x ∈ xs, Address g x.branch)
    (room : l.state.deferred.val.length + xs.length ≤ Usize.max) (n : reports.Reports)
    (table : modules.source.Inputs) :
    ∃ k h out, Loader.execute l g n table = .ok (k,h,out) := by
  have state : Silent c l g n (Loading.visits c xs) := ⟨cold,align,xs,rfl,skip,safe,room⟩
  obtain ⟨k,h,out,run,_⟩ := execute (inputs := table) silent_next state stack
  exact ⟨k,h,out,run⟩

end RustM4.SourceImage.Imported
