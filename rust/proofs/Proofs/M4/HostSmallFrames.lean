import Proofs.M4.HostSmallLevels
import Proofs.M4.HostWalk

/-! If there is a relevant lexical owner, there is only one.
The finished traversal excludes a path back to that owner below
itself, so no frame can retain the same owner twice. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}


private def Under (d : Network) (i : graph.Instance) (p : Part) : Prop :=
  ∀ h, Tall (Kid d) h (.Body i) → ∃ k < h, Tall (Kid d) k p

private theorem Under.next (prior : Under d i p) (edge : Kid d p q) : Under d i q := by
  intro h high
  obtain ⟨k,lt,bound⟩ := prior h high
  cases bound with
  | intro kids => exact ⟨_,by omega,kids _ edge⟩

private theorem Under.ne (loop : Under d i (.Body i)) {h} (high : Tall (Kid d) h (.Body i)) : False := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    obtain ⟨k,lt,bound⟩ := loop h high
    exact ih k lt bound

private def Bound (d : Network) (y : Path) (p : Part) (path : Path) : Prop :=
  path = [] ∨ ∃ i, y = [i] ∧ path = [i] ∧ Under d i p

variable {y : Path}

private theorem Bound.step (prior : Bound d y p path) (edge : Kid d p q) :
    Bound d y q path := by
  rcases prior with empty|⟨j,same,one,lower⟩
  · exact .inl empty
  exact .inr ⟨j,same,one,lower.next edge⟩

private theorem around_empty (policy : ∀ i, keep i = true → g.levels.val = [] ∧ y = [i])
    {v} (up : Around g keep v path) : path = [] := by
  induction up with
  | root => rfl
  | @level q b a p get _ _ ih =>
    have off : keep b.view = false := by
      cases on : keep b.view with
      | false => rfl
      | true => simp [(policy _ on).1] at get
    simp [inside,off,outside,ih]

private theorem bounded (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (policy : ∀ i, keep i = true → g.levels.val = [] ∧ y = [i])
    (seen : Seen g keep root f) : Bound d y f.part f.path := by
  induction seen with
  | root => exact .inl rfl
  | @under prior cs c seen down mem ih =>
    have node := seen.reached table here
    have high := finishes_tall sv.finished _ ((sv.reached _).mpr node.1)
    have edge : Kid d prior.part c.part := below_edge table node.2 down _ mem
    cases down with
    | @body i p n a arcs names stored live kids named =>
      rw [(twin (p := []) (n := n) mem).1]
      cases on : keep i with
      | false =>
        simp only [inside,on,Bool.false_eq_true,↓reduceIte,outside]
        split
        · exact .inl rfl
        exact ih.step edge
      | true =>
        have same := (policy _ on).2
        have empty : p = [] := by
          rcases ih with empty|⟨j,eq,_,lower⟩
          · exact empty
          have := (List.cons.inj (eq.symm.trans same)).1
          subst j
          exact (lower.ne high).elim
        refine .inr ⟨i,same,by simp [inside,on,outside,empty],?_⟩
        intro h above
        cases above with
        | intro kids => exact ⟨_,by omega,kids _ edge⟩
    | waiting =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact .inl rfl
    | level _ _ _ _ up =>
      exact .inl ((twin (p := []) (n := none) mem).1.trans (around_empty policy up))
    | expr _ | rows _ =>
      rw [(twin (p := []) (n := none) mem).1]
      exact ih.step edge
    | head | patterns => cases mem

theorem contexts (small : Short g) (stored : Host.Storage.Stored g)
    (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (marks : ∀ i, keep i = true ↔ Listed g d root i) :
    ∃ y : Path, y.length ≤ 1 ∧ ∀ f, Seen g keep root f → f.path = [] ∨ f.path = y := by
  have policy : ∃ y : Path, y.length ≤ 1 ∧ ∀ i, keep i = true → g.levels.val = [] ∧ y = [i] := by
    by_cases hit : ∃ j, Listed g d root j
    · obtain ⟨j,listed⟩ := hit
      obtain ⟨none,unique⟩ := active small stored table listed
      exact ⟨[j],by simp,fun i on => ⟨none,by rw [unique i ((marks i).mp on)]⟩⟩
    exact ⟨[],by simp,fun i on => (hit ⟨i,(marks i).mp on⟩).elim⟩
  obtain ⟨y,short,rule⟩ := policy
  refine ⟨y,short,fun f seen => ?_⟩
  rcases bounded table here sv rule seen with empty|⟨i,eq,one,_⟩
  · exact .inl empty
  exact .inr (one.trans eq.symm)

end RustM4.HostRules.Small
