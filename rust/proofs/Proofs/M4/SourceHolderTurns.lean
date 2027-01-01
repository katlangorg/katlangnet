import Relations.M4.WrittenRows

/-! Count holder publications from written order, independently of
whether the owner has a selected signature or any charge left. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph}

/-- How often a list of rows enters another holder. -/
def turns (id : graph.Instance) : graph.Instance → List scope.Row → Nat
  | _,[] => 0
  | prev,z :: zs => (if z.container ≠ id ∧ prev ≠ z.container then 1 else 0) + turns id z.container zs

/-- The holders that one level enters. -/
def entered (s : scope.Scopes) (id : graph.Instance) : Nat :=
  match s.levels.val[id.val]? with
  | some l => turns id id l.written.val
  | none => 0

/-! ## Turns to a holder -/

private theorem same_turns {owner : graph.Instance} {i xs part} (rest : List scope.Row)
    (run : Consecutive owner i xs part) : ∀ prev, ∃ next,
      turns owner prev (part ++ rest) = turns owner next rest := by
  induction run with
  | endAt => exact fun prev => ⟨prev,rfl⟩
  | next _ ih =>
    intro prev
    obtain ⟨next,eq⟩ := ih owner
    refine ⟨next,?_⟩
    simpa [turns] using eq

private theorem held_turns (owner holder : graph.Instance) (rest : List scope.Row) :
    ∀ (rhs : List graph.Node) prev, ∃ next,
      turns owner prev (rhs.map (assignment holder) ++ rest) ≤ 1 + turns owner next rest ∧
      (prev = holder → turns owner prev (rhs.map (assignment holder) ++ rest) =
        turns owner next rest) := by
  intro rhs
  induction rhs with
  | nil => exact fun prev => ⟨prev,by simp,fun _ => rfl⟩
  | cons x xs ih =>
    intro prev
    obtain ⟨next,_,same⟩ := ih holder
    have here : ∀ y, (assignment holder y).container = holder := fun _ => rfl
    refine ⟨next,?_,?_⟩
    · simp only [List.map_cons,List.cons_append,turns,here]
      rw [same rfl]
      split <;> omega
    · rintro rfl
      simp only [List.map_cons,List.cons_append,turns,here]
      rw [same rfl]
      simp

private theorem woven_turns {owner : graph.Instance} {nodes ms i j rows}
    (w : Woven g owner nodes ms i j rows) (tail : List scope.Row)
    (still : ∀ prev, turns owner prev tail = 0) :
    ∀ prev, turns owner prev (rows ++ tail) ≤ ms.length := by
  induction w with
  | nil => exact fun prev => by simp [still prev]
  | skip _ _ _ _ ih => exact fun prev => (ih prev).trans (by simp)
  | @holder m p a ms i j rows n part rhs _ _ _ _ run _ ih =>
    intro prev
    rw [List.append_assoc,List.append_assoc]
    obtain ⟨one,eq⟩ := same_turns _ run prev
    obtain ⟨two,le,_⟩ := held_turns owner p.body (rows ++ tail) rhs one
    rw [eq]
    have := ih two
    simp only [List.length_cons]
    omega

/-- A body turns to a holder at most once for each of its declarations. -/
theorem written_turns {i : graph.Instance} {a : graph.Algorithm} {rows}
    (read : g.bodies.val[i.val]? = some a) (w : Written g i rows) :
    ∀ prev, turns i prev rows ≤ a.properties.val.length := by
  obtain ⟨b,nodes,j,left,right,again,_,weave,rest,rfl⟩ := w
  cases Option.some.inj (read.symm.trans again)
  refine woven_turns weave right fun prev => ?_
  obtain ⟨next,eq⟩ := same_turns [] rest prev
  rw [List.append_nil] at eq
  rw [eq]
  rfl

private theorem numbered {owner : graph.Instance} {j xs rows}
    (run : Consecutive owner j xs rows) : ∀ r ∈ rows, r.container = owner := by
  induction run with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | rest
    · rfl
    exact ih r rest

private theorem woven_holders {owner : graph.Instance} {nodes ms i j rows}
    (w : Woven g owner nodes ms i j rows)
    (inside : ∀ x ∈ g.members.val, x.body.val < g.bodies.val.length)
    (low : owner.val < g.bodies.val.length) :
    ∀ r ∈ rows, r.container.val < g.bodies.val.length := by
  induction w with
  | nil => simp
  | skip _ _ _ _ ih => exact ih
  | holder get _ _ _ part _ ih =>
    intro r hit
    rcases List.mem_append.mp hit with front | rest
    · rcases List.mem_append.mp front with before | side
      · rw [numbered part r before]; exact low
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp side
      exact inside _ (List.mem_of_getElem? get)
    exact ih r rest

/-- The holder of every row is a stored body. -/
theorem written_holders {i : graph.Instance} {rows} (w : Written g i rows)
    (inside : ∀ x ∈ g.members.val, x.body.val < g.bodies.val.length) :
    ∀ r ∈ rows, r.container.val < g.bodies.val.length := by
  obtain ⟨b,nodes,j,left,right,read,_,weave,rest,rfl⟩ := w
  have low := (List.getElem?_eq_some_iff.mp read).choose
  intro r hit
  rcases List.mem_append.mp hit with hit | hit
  · exact woven_holders weave inside low r hit
  rw [numbered rest r hit]
  exact low

theorem turns_le_length (owner prev : graph.Instance) (rows : List scope.Row) :
    turns owner prev rows ≤ rows.length := by
  induction rows generalizing prev with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    rw [turns,List.length_cons]
    have := ih row.container
    split <;> omega

end RustM4.Configured.SourceScheduledRewriting
