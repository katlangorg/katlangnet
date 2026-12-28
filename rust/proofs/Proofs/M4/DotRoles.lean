import Relations.M4.DotRoles
import Proofs.M4.Closest
import Proofs.M4.Breaks

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {s : signature.Selection} {w : budget.Meter} {g : graph.Graph} {n : graph.Node} {refs : References}
variable {receiver fallback : graph.Node} {e : graph.Expression} {inputs : Inputs}
variable {rows : Option graph.Rows}

theorem recovered (valid : Present g refs n) : roles.References.route refs n =
    .ok (route refs n) := by
  rw [roles.References.route,source valid.place,bind_ok]
  cases h : written refs.map n with
  | none => simp [route,observation,h]
  | some i =>
    have get := List.getElem?_eq_getElem (valid.raw _ h)
    simp [route,observation,h,get,reference get]

theorem code (kind : Slots) (index : Usize) (known : Bool) (guard : Option Key) :
    ∃ b, roles.position kind index known = .ok b ∧
      roles.role b guard = .ok (argument kind index.val known guard) :=
  returned (positions kind index known guard)

theorem decided (valid : Present g refs n)
    (stored : ∀ i, rows = some i → ∃ v, g.rows.val[i.val]? = some v) :
    roles.decisive g refs n rows = .ok (decisive g refs n rows) := by
  rw [roles.decisive.eq_def,first_read valid,bind_ok,slot valid.head,bind_ok,decisive]
  cases argumentsOf g (first g refs n) <;> try rfl
  cases rows with
  | none => rfl
  | some i =>
    obtain ⟨v,get⟩ := stored i rfl
    simp [graph.Graph.bundle_items,fetch,get]
    cases v.val <;> simp

set_option maxHeartbeats 1700000 in
theorem receiver_width (a : Answers s g refs inputs) (p : Present g refs receiver)
    (read : g.nodes.val[receiver.val]? = some e) (role : Role) (unsure : Bool)
    (room : Funded inputs s.gates w) :
    ∃ t c, roles.Selection.receiver_known s g refs receiver role unsure w =
      .ok (!wide g refs inputs receiver e.term role unsure,{s with gates := t},c) ∧
        Funded inputs t c := by
  obtain ⟨t,c,run,ok⟩ := a.positions p read role room
  have decl := lookup p
  rw [roles.Selection.receiver_known.eq_def,(Admit.expr_iff g _ _).mpr read,bind_ok]
  cases kind : e.term <;> try (refine ⟨s.gates,w,?_,room⟩; simp [form,bare,wide]; done)
  case Dot _ _ _ args _ =>
    cases args
    · rw [kind] at run
      cases unsure <;> cases found : member g refs receiver <;>
        first
        | (refine ⟨s.gates,w,?_,room⟩; simp [form,bare,wide,decl,found,core.option.Option.is_none]; done)
        | (refine ⟨t,c,?_,ok⟩; simp [form,bare,wide,decl,found,core.option.Option.is_none,run])
    exact ⟨s.gates,w,by simp [form,bare,wide],room⟩
  case Read =>
    rw [kind] at run
    cases unsure <;> cases found : member g refs receiver <;>
      first
      | (refine ⟨s.gates,w,?_,room⟩; simp [form,bare,wide,decl,found,core.option.Option.is_none]; done)
      | (refine ⟨t,c,?_,ok⟩; simp [form,bare,wide,decl,found,core.option.Option.is_none,run])

set_option maxHeartbeats 1800000 in
theorem dot_roles (a : Answers s g refs inputs) (room : Funded inputs s.gates w)
    (here : Present g refs n) (left : Present g refs receiver) (target : Present g refs fallback)
    (stored : ∀ i, rows = some i → ∃ v, g.rows.val[i.val]? = some v)
    (read : g.nodes.val[receiver.val]? = some e) :
    ∃ t c, roles.Selection.edge s g refs n receiver (fallback,rows) w =
      .ok (edge g refs inputs n receiver fallback rows e.term,{s with gates := t},c) ∧
      Funded inputs t c := by
  have written := slot here.body
  have fallbackKind := slot target.body
  obtain ⟨_,_,spec⟩ := a.facts
  have guard := guarded (spec.guard left)
  rw [roles.Selection.edge]
  simp only [uncurry_apply_pair,recovered here,bind_ok,edge]
  cases term : route refs n with
  | Pending | Failure | BranchOnly _ =>
    exact ⟨s.gates,w,by simp [roles.neutral,neutral,roles.arguments,quiet],room⟩
  | Declared m => exact ⟨s.gates,w,by simp [callable here,written,roles.arguments],room⟩
  | Intrinsic miss what =>
    refine ⟨s.gates,w,?_,room⟩
    cases miss with
    | Always => simp [roles.role,roles.arguments,quiet]
    | May =>
      simp only [guard,bind_ok]
      cases inputs.guard receiver <;>
        simp [roles.role,roles.neutral,roles.arguments,neutral,quiet,core.option.Option.is_none]
  | Extension miss =>
    cases miss with
    | Always =>
      obtain ⟨_,pos,role⟩ := code (argumentsOf g (callee g refs fallback)) 0#usize true none
      obtain ⟨t,c,width,ok⟩ := receiver_width a left read
        (argument (argumentsOf g (callee g refs fallback)) 0 true none) false room
      exact ⟨t,c,by simp [callable target,fallbackKind,pos,role,width,roles.arguments,extend],ok⟩
    | May =>
      simp only [guard,bind_ok]
      cases hole : inputs.guard receiver with
      | none =>
        exact ⟨s.gates,w,by simp [roles.neutral,roles.arguments,neutral,quiet,core.option.Option.is_none],room⟩
      | some k =>
        simp only [core.option.Option.is_none,decided target stored,bind_ok]
        cases decisive g refs fallback rows with
        | false => exact ⟨s.gates,w,by simp [roles.neutral,roles.arguments,neutral,quiet],room⟩
        | true =>
          obtain ⟨_,pos,role⟩ :=
            code (argumentsOf g (callee g refs fallback)) 0#usize true (some k)
          obtain ⟨t,c,width,ok⟩ := receiver_width a left read
            (argument (argumentsOf g (callee g refs fallback)) 0 true (some k)) true room
          exact ⟨t,c,by simp [callable target,fallbackKind,pos,role,width,roles.arguments,extend],ok⟩

end RustM4.Roles
