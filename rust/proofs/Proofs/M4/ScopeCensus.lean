import Proofs.M4.ScopeMeasure
import Relations.M4.Initial

/-! A new expression consumes one vacant site and extends one
occurrence list. A new body consumes one vacant level and extends
one child list. Use the same measures as traversal termination. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {base math a : graph.Algorithm} {l outer : scope.Level} {e : scope.Entry}
  {ts jobs : Jobs}

def occurrences (l : scope.Level) := l.occurrences.val.length

def descendants (l : scope.Level) := l.children.val.length

structure Census (g : graph.Graph) (s : scope.Scopes) : Prop where
  levels : s.levels.val.length = g.bodies.val.length
  sites : s.sites.val.length = g.nodes.val.length
  indexed : s.indexed.val.length = g.patterns.val.length
  empty : ∀ l ∈ s.levels.val, l.ingress = none → l.written.val = []
  visits : total occurrences s.levels.val + total absent s.sites.val = g.nodes.val.length
  edges : total descendants s.levels.val = s.order.val.length
  entered : total unassigned s.levels.val + s.order.val.length ≤ g.bodies.val.length
  deferred : s.regions.val.length ≤ s.order.val.length
  unused : s.unused.val.length ≤ s.order.val.length

theorem at_most_total {α} (cost : α → Nat) {xs : List α} {x} (mem : x ∈ xs) :
    cost x ≤ total cost xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [show total cost (y::ys) = cost y + total cost ys by simp [total]]
    rcases List.mem_cons.mp mem with rfl|seen
    · omega
    exact (ih seen).trans (Nat.le_add_left _ _)

theorem all_set {α} {P : α → Prop} {xs : List α} (all : ∀ x ∈ xs, P x)
    (i : Nat) {y} (next : P y) : ∀ x ∈ xs.set i y, P x := by
  intro x mem
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp mem
  by_cases same : i = j
  · subst j
    have low := (List.getElem?_eq_some_iff.mp atIndex).choose
    rw [List.length_set] at low
    rw [List.getElem?_set_self low] at atIndex
    rwa [←Option.some.inj atIndex]
  rw [List.getElem?_set_ne same] at atIndex
  exact all x (List.mem_of_getElem? atIndex)

private theorem zero_sum {α} (cost : α → Nat) {xs : List α}
    (empty : ∀ x ∈ xs, cost x = 0) : total cost xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨zero,rest⟩ := List.forall_mem_cons.mp empty
    simpa [total,zero] using ih rest

private theorem vacancies (ls : List scope.Level) : total unassigned ls ≤ ls.length := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    have step : unassigned l ≤ 1 := by unfold unassigned;split <;> decide
    rw [show total unassigned (l::ls) = unassigned l + total unassigned ls by simp [total]]
    rw [List.length_cons]
    omega

theorem Initial.census (seed : Initial s g p base math) : Census g s := by
  obtain ⟨l,u,v,rows,_,_,fresh,blank,levels⟩ := seed.levels
  have shape : ∀ x ∈ s.levels.val, (x.ingress = none → x.written.val = []) ∧
      occurrences x = 0 ∧ descendants x = 0 := by
    rw [levels]
    refine all_set (all_set ?_ _ ?_) _ ?_
    · intro x mem
      simp only [List.mem_replicate] at mem
      simp [mem.2,rows,occurrences,descendants,fresh,blank]
    all_goals simp [occurrences,descendants,fresh,blank]
  have length : s.levels.val.length = g.bodies.val.length := by simp [levels]
  refine ⟨length,by simp [seed.sites],seed.flags,fun x mem => (shape x mem).1,
    ?_,?_,?_,by simp [seed.regions,seed.order],by simp [seed.unused,seed.order]⟩
  · rw [zero_sum occurrences (fun x mem => (shape x mem).2.1),seed.sites]
    simp [total,absent]
  · rw [zero_sum descendants (fun x mem => (shape x mem).2.2),seed.order]
    rfl
  simpa [seed.order,length] using vacancies s.levels.val

end RustM4.Ownership
