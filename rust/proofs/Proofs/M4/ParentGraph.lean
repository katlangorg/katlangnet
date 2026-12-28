import Relations.M4.ParentGraph

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural

variable {d : Network} {g : graph.Graph} {root : Part} {seen xs out : List Part}

theorem Tour.unique (one : Tour d seen xs out) {other} (two : Tour d seen xs other) :
    out = other := by
  induction one generalizing other with
  | halt => cases two;rfl
  | skip old _ ih =>
    cases two with
    | skip _ step => exact ih step
    | enter fresh => exact (fresh old).elim
  | enter fresh _ ih =>
    cases two with
    | skip old => exact (fresh old).elim
    | enter _ step => exact ih step

theorem Tour.keeps (tour : Tour d seen xs out) : seen ⊆ out := by
  induction tour with
  | halt => exact fun _ h => h
  | skip _ _ ih => exact ih
  | enter _ _ ih => exact fun _ h => ih (List.mem_append_left _ h)

theorem Tour.pending (tour : Tour d seen xs out) : xs ⊆ out := by
  induction tour with
  | halt => simp
  | skip old tail ih => exact List.cons_subset.mpr ⟨tail.keeps old,ih⟩
  | enter _ tail ih =>
    exact List.cons_subset.mpr ⟨tail.keeps (by simp),fun _ h => ih (List.mem_append_right _ h)⟩

theorem Tour.expand (tour : Tour d seen xs out) (p : Part) (mem : p ∈ out)
    (fresh : p ∉ seen) : destinations d p ⊆ out := by
  induction tour with
  | halt => contradiction
  | skip _ _ ih => exact ih mem fresh
  | @enter a history _ _ _ tail ih =>
    by_cases same : p = a
    · subst p
      exact fun _ h => tail.pending (List.mem_append_left _ h)
    exact ih mem (by simp [fresh,same])

theorem Tour.sound (tour : Tour d seen xs out)
    (past : ∀ p ∈ seen, Reached d root p) (future : ∀ p ∈ xs, Reached d root p) :
    ∀ p ∈ out, Reached d root p := by
  induction tour with
  | halt => exact past
  | skip _ _ ih => exact ih past (fun p h => future p (.tail _ h))
  | @enter p _ _ _ _ _ ih =>
    have reached := future p List.mem_cons_self
    apply ih
    · intro r hr
      rcases List.mem_append.mp hr with old|here
      · exact past _ old
      exact (List.mem_singleton.mp here).symm ▸ reached
    intro r hr
    rcases List.mem_append.mp hr with child|later
    · exact .next reached child
    exact future _ (.tail _ later)

theorem Tour.exact (tour : Tour d [] [root] out) (p : Part) : p ∈ out ↔ Reached d root p := by
  constructor
  · exact tour.sound (by simp) (by simp [Reached.here]) p
  intro hit
  induction hit with
  | here => exact tour.pending (by simp)
  | next _ edge ih => exact tour.expand _ ih (by simp) edge

theorem Reached.inside {p} (hit : Reached d root p) (valid : Describes g d)
    (mem : root ∈ d.nodes) : p ∈ d.nodes := by
  induction hit with
  | here => exact mem
  | next _ edge ih =>
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp edge
    exact valid.closed _ ih _ inside

theorem Reached.bounded {k} (hit : Reached d root (.Level k)) (valid : Describes g d)
    (mem : root ∈ d.nodes) : k.val < g.levels.val.length := by
  have read := valid.read _ (hit.inside valid mem)
  generalize d.children (.Level k) = edges at read
  cases read with
  | level get => exact (List.getElem?_eq_some_iff.mp get).choose

end RustM4.ParentGraph
