import Proofs.M4.RoleInputs

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership «structure» signature

variable {g : graph.Graph} {refs : References} {n : graph.Node} {s : signature.Selection}
variable {m : Inputs} {w : budget.Meter} {e : graph.Expression}

/-- Query meanings are stable as use records and the answer cache grow. -/
structure Answers (s : signature.Selection) (g : graph.Graph) (refs : References) (m : Inputs) : Prop where
  tables : Tables refs.scopes
  facts : ∃ spell, Function.Injective spell ∧ Queries s g refs spell m

theorem answers {spell : Spell} (t : Tables refs.scopes) (inj : Function.Injective spell)
    (inputs : Queries s g refs spell m) : Answers s g refs m := ⟨t,spell,inj,inputs⟩

theorem Answers.reset (a : Answers s g refs m) (v : alloc.vec.Vec Use) (t : Gates) :
    Answers (scanning s v t) g refs m := by
  obtain ⟨tables,spell,inj,h⟩ := a
  exact answers tables inj ⟨h.marker,fun p => (h.head p).reset v t,fun p => (h.guard p).reset v⟩

theorem Answers.blocked (a : Answers s g refs m) (p : Present g refs n)
    (room : Funded m s.gates w) :
    ∃ t c, roles.Selection.blocks s g refs n w = .ok (m.missing n,{s with gates := t},c) ∧
      Funded m t c := by
  obtain ⟨tables,spell,inj,h⟩ := a
  exact blocks tables inj p (h.head p) room

theorem Answers.marked (a : Answers s g refs m) (p : Present g refs n) :
    roles.References.marker_of refs g n = .ok (m.marker n) := by
  obtain ⟨_,_,_,h⟩ := a
  exact mark p (h.marker p)

private def explicitSpread : graph.Term → Bool
  | .Spread _ _ => true
  | _ => false

private theorem spreads_value (g : graph.Graph) (refs : References) (m : Inputs) (n : graph.Node)
    (t : graph.Term) (mode : Role) :
    spreads g refs m n t mode = if explicitSpread t then true else
      if (m.marker n).isSome then
        if bare t && (member g refs n).isSome then
          match mode with
          | .Callable => false
          | _ => !m.missing n && m.required n
        else true
      else false := by cases t <;> rfl

set_option maxHeartbeats 1500000 in
theorem Answers.positions (a : Answers s g refs m) (ready : Present g refs n)
    (here : g.nodes.val[n.val]? = some e) (role : Role) (room : Funded m s.gates w) :
    ∃ t c, roles.Selection.breaks_positions s g refs n role w =
      .ok (spreads g refs m n e.term role,{s with gates := t},c) ∧ Funded m t c := by
  obtain ⟨tables,spell,inj,h⟩ := a
  have ask := lifts tables inj ready (h.head ready) room
  have hint := mark ready (h.marker ready)
  have eq := lookup ready
  rw [roles.Selection.breaks_positions.eq_def,(Admit.expr_iff g _ _).mpr here,bind_ok]
  conv =>
    enter [1,t,1,c,1,1,1]
    tactic =>
      refine Eq.trans (b := Result.ok (explicitSpread e.term)) ?_ rfl
      cases e.term <;> rfl
  simp only [bind_ok,spreads_value,hint,roles.References.marked_call,
    (Admit.expr_iff g _ _).mpr here,form,eq]
  cases explicitSpread e.term
  · cases m.marker n with
    | none => exact ⟨s.gates,w,rfl,room⟩
    | some =>
      cases bare e.term
      · exact ⟨s.gates,w,by simp [core.option.Option.is_none],room⟩
      cases member g refs n with
      | none => exact ⟨s.gates,w,by simp [core.option.Option.is_none],room⟩
      | some =>
        cases role with
        | Callable => exact ⟨s.gates,w,by simp [core.option.Option.is_none],room⟩
        | _ => simpa [core.option.Option.is_none] using ask
  exact ⟨s.gates,w,rfl,room⟩

end RustM4.Roles
