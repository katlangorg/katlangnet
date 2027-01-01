import Proofs.M4.SourceWrittenSurveyPositions

/-! Read back the answers of the queries actually made by a successful
survey. A hit uses the provenance of the gate and a miss uses the
meter of the supply test itself. -/

namespace RustM4.Configured.SourceWrittenSurvey.Consumers

open Roles

open Aeneas.Std katlang_kernel Ownership «structure» signature

variable {g : graph.Graph} {refs : References} {n : graph.Node} {s : signature.Selection}
variable {spell : Spell} {m : Inputs} {w : budget.Meter}

def Says {α : Type} (x : α) (call : Result (α × signature.Selection × budget.Meter)) : Prop :=
  ∀ ⦃b t u⦄, call = .ok (b,t,u) → u.failure = none → b = x

@[simp] private theorem says_ok {α : Type} (x : α) (s : signature.Selection) (w : budget.Meter) :
    Says x (.ok (x,s,w)) := by
  intro b t u call _
  cases Result.ok_injective call
  rfl

private theorem checked {i : graph.Instance} {j : graph.Patterns}
    (tables : Tables refs.scopes) (inj : Function.Injective spell)
    (test : Check g refs.scopes spell m n i j) (room : Valid g refs.scopes s.gates) :
    Says (m.missing n) (do
      let hit ← scope.Index.get s.gates i j
      match hit with
      | none =>
        let (b,c) ← scope.Scopes.supplies refs.scopes g i j w
        let (_,t) ← scope.Index.insert s.gates i j b
        .ok (decide (¬ b = true),{s with gates := t},c)
      | some b => .ok (decide (¬ b = true),s,w) : Result _) := by
  obtain ⟨hit,get,exactly⟩ := indexed room.aligned i j
  rw [get,bind_ok]
  have gate := test.1
  intro b d u call paid
  cases hit with
  | some z =>
    cases Result.ok_injective call
    have answer := (room.entries i j z ((exactly z).mp rfl)).answer (r := refs) tables inj test
    simp [Inputs.missing,gate,answer]
  | none =>
    obtain ⟨⟨z,v⟩,supply,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    have answer := (Tested.clean supply paid).answer (r := refs) tables inj test
    simp [Inputs.missing,gate,answer]

private theorem blocks (tables : Tables refs.scopes) (inj : Function.Injective spell)
    (ready : Present g refs n) (query : Query s g refs spell m n) (room : Valid g refs.scopes s.gates) :
    Says (m.missing n) (roles.Selection.blocks s g refs n w) := by
  rw [roles.Selection.blocks,source ready.place,bind_ok]
  unfold Query at query
  cases raw : written refs.map n with
  | none =>
    simp [original,raw] at query
    simp [Inputs.missing,query.1]
  | some i =>
    simp only [location refs raw,bind_ok]
    cases pos : original refs n with
    | none =>
      simp [pos] at query
      simp [Inputs.missing,query.1]
    | some site =>
      simp only [pos] at query
      obtain ⟨a,stored,query⟩ := query
      have fixed : signature.equations.closed g site.owner = .ok (closed a.kind) := by
        rw [signature.equations.closed,(Admit.body_iff g _ _).mpr stored,bind_ok]
        cases a.kind <;> rfl
      simp only [fixed,bind_ok]
      cases cal : callee g refs n with
      | none =>
        simp only [cal] at query
        cases closed a.kind <;>
          simp [Inputs.missing,query.1,callable ready,cal]
      | some id =>
        simp only [cal] at query
        obtain ⟨p,q,d,head,_,req,check⟩ := query
        have contractAt := head.read.1
        cases closedAt : closed a.kind with
        | false =>
          simp [closedAt] at check
          simp [Inputs.missing,check]
        | true =>
          simp only [↓reduceIte,callable ready,cal,bind_ok,contractAt]
          cases p with
          | none =>
            have nd : d = false := req
            simp [nd] at check
            simp [Inputs.missing,check]
          | some p =>
            simp only [req.read,bind_ok]
            cases d
            · simp at check
              simp [Inputs.missing,check]
            simp [closedAt] at check
            exact checked tables inj check room

private theorem lifts (tables : Tables refs.scopes) (inj : Function.Injective spell)
    (ready : Present g refs n) (query : Query s g refs spell m n) (room : Valid g refs.scopes s.gates) :
    Says (!m.missing n && m.required n) (roles.Selection.lifts s g refs n w) := by
  have miss := blocks (w := w) tables inj ready query room
  rw [roles.Selection.lifts,source ready.place,bind_ok]
  unfold Query at query
  cases raw : written refs.map n with
  | none =>
    simp [original,raw] at query
    simp [query.2]
  | some i =>
    simp only [location refs raw,bind_ok]
    cases pos : original refs n with
    | none =>
      simp [pos] at query
      simp [query.2,core.option.Option.is_some]
    | some site =>
      rw [ite_eq_left (show core.option.Option.is_some (some site) = true from rfl)]
      simp only [pos] at query
      obtain ⟨_,_,query⟩ := query
      simp only [callable ready,bind_ok]
      cases cal : callee g refs n with
      | none =>
        simp only [cal] at query
        simp [query.2]
      | some id =>
        simp only [cal] at query
        obtain ⟨_,q,_,head,req,_,_⟩ := query
        simp only [head.read.2,bind_ok]
        cases q with
        | none =>
          have off : m.required n = false := req
          simp [off]
        | some q =>
          simp only [req.read,bind_ok]
          cases on : m.required n
          · simp
          intro b d u call paid
          obtain ⟨⟨z,_,_⟩,ask,call⟩ := returned call
          cases Result.ok_injective call
          simp [miss ask paid]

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
theorem breaks {e : graph.Expression} (a : Answers s g refs m) (ready : Present g refs n)
    (here : g.nodes.val[n.val]? = some e) (role : Role) (room : Valid g refs.scopes s.gates) :
    Says (spreads g refs m n e.term role) (roles.Selection.breaks_positions s g refs n role w) := by
  obtain ⟨tables,spell,inj,h⟩ := a
  have ask := lifts (w := w) tables inj ready (h.head ready) room
  have hint := mark ready (h.marker ready)
  have eq := lookup ready
  rw [roles.Selection.breaks_positions.eq_def,(Admit.expr_iff g _ _).mpr here,bind_ok]
  conv =>
    enter [2,1]
    tactic =>
      refine Eq.trans (b := Result.ok (explicitSpread e.term)) ?_ rfl
      cases e.term <;> rfl
  simp only [bind_ok,spreads_value,hint,roles.References.marked_call,
    (Admit.expr_iff g _ _).mpr here,form,eq]
  cases explicitSpread e.term
  · cases m.marker n with
    | none => exact says_ok ..
    | some =>
      cases bare e.term
      · simp [core.option.Option.is_none]
      cases member g refs n with
      | none => simp [core.option.Option.is_none]
      | some =>
        cases role with
        | Callable => simp [core.option.Option.is_none]
        | _ => simpa [core.option.Option.is_none] using ask
  exact says_ok ..

variable {receiver fallback : graph.Node} {e : graph.Expression} {inputs : Inputs}
  {rows : Option graph.Rows}

set_option maxHeartbeats 1700000 in
private theorem receiver_width (a : Answers s g refs inputs) (p : Present g refs receiver)
    (read : g.nodes.val[receiver.val]? = some e) (role : Role) (unsure : Bool)
    (room : Valid g refs.scopes s.gates) :
    Says (!wide g refs inputs receiver e.term role unsure)
      (roles.Selection.receiver_known s g refs receiver role unsure w) := by
  have run := breaks (w := w) a p read role room
  have decl := lookup p
  rw [roles.Selection.receiver_known.eq_def,(Admit.expr_iff g _ _).mpr read,bind_ok]
  cases kind : e.term <;> try (simp [form,bare,wide]; done)
  case Dot _ _ _ args _ =>
    cases args
    · rw [kind] at run
      cases unsure <;> cases found : member g refs receiver <;>
        first
        | (simp [form,bare,wide,decl,found,core.option.Option.is_none]; done)
        | (simp [form,bare,wide,decl,found,core.option.Option.is_none];
           intro b d u call paid;
           obtain ⟨⟨z,_,_⟩,ask,call⟩ := returned call;
           cases Result.ok_injective call;
           simp [run ask paid])
    simp [form,bare,wide]
  case Read =>
    rw [kind] at run
    cases unsure <;> cases found : member g refs receiver <;>
      first
      | (simp [form,bare,wide,decl,found,core.option.Option.is_none]; done)
      | (simp [form,bare,wide,decl,found,core.option.Option.is_none];
         intro b d u call paid;
         obtain ⟨⟨z,_,_⟩,ask,call⟩ := returned call;
         cases Result.ok_injective call;
         simp [run ask paid])

set_option maxHeartbeats 1800000 in
theorem dot_roles (a : Answers s g refs inputs) (room : Valid g refs.scopes s.gates)
    (here : Present g refs n) (left : Present g refs receiver) (target : Present g refs fallback)
    (stored : ∀ i, rows = some i → ∃ v, g.rows.val[i.val]? = some v)
    (read : g.nodes.val[receiver.val]? = some e) :
    Says (edge g refs inputs n receiver fallback rows e.term)
      (roles.Selection.edge s g refs n receiver (fallback,rows) w) := by
  have written := slot here.body
  have fallbackKind := slot target.body
  obtain ⟨_,_,spec⟩ := a.facts
  have guard := guarded (spec.guard left)
  rw [roles.Selection.edge]
  simp only [uncurry_apply_pair,recovered here,bind_ok,edge]
  cases term : route refs n with
  | Pending | Failure | BranchOnly _ =>
    simp [roles.neutral,neutral,roles.arguments,quiet]
  | Declared m => simp [callable here,written,roles.arguments]
  | Intrinsic miss what =>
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
      have width := receiver_width (w := w) a left read
        (argument (argumentsOf g (callee g refs fallback)) 0 true none) false room
      simp [callable target,fallbackKind,pos,role,roles.arguments]
      intro b d u call paid
      obtain ⟨⟨z,_,_⟩,ask,call⟩ := returned call
      cases Result.ok_injective call
      simp [width ask paid,extend]
    | May =>
      simp only [guard,bind_ok]
      cases hole : inputs.guard receiver with
      | none =>
        simp [roles.neutral,roles.arguments,neutral,quiet,core.option.Option.is_none]
      | some k =>
        simp only [core.option.Option.is_none,decided target stored,bind_ok]
        cases decisive g refs fallback rows with
        | false => simp [roles.neutral,roles.arguments,neutral,quiet]
        | true =>
          obtain ⟨_,pos,role⟩ :=
            code (argumentsOf g (callee g refs fallback)) 0#usize true (some k)
          have width := receiver_width (w := w) a left read
            (argument (argumentsOf g (callee g refs fallback)) 0 true (some k)) true room
          simp [callable target,fallbackKind,pos,role,roles.arguments]
          intro b d u call paid
          obtain ⟨⟨z,_,_⟩,ask,call⟩ := returned call
          cases Result.ok_injective call
          simp [width ask paid,extend]

end RustM4.Configured.SourceWrittenSurvey.Consumers
