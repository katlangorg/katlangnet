import Proofs.M4.RoleHead

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership «structure» signature

variable {g : graph.Graph} {refs : References} {n : graph.Node} {s : signature.Selection}
variable {spell : Spell} {m : Inputs} {w : budget.Meter}

/-- A cache miss inspects binders in order through the first failure.
Even a negative answer is then stable for this owner and contract. -/
theorem checked {i : graph.Instance} {j : graph.Patterns}
    (tables : Tables refs.scopes) (inj : Function.Injective spell)
    (test : Check g refs.scopes spell m n i j) (room : Funded m s.gates w) :
    ∃ t c, (do
      let hit ← scope.Index.get s.gates i j
      match hit with
      | none =>
        let (b,c) ← scope.Scopes.supplies refs.scopes g i j w
        let (_,t) ← scope.Index.insert s.gates i j b
        .ok (decide (¬ b = true),{s with gates := t},c)
      | some b => .ok (decide (¬ b = true),s,w) : Result _) =
        .ok (m.missing n,{s with gates := t},c) ∧ Funded m t c := by
  obtain ⟨key,levels,xs,parents,group,supplied,cost⟩ := test
  obtain ⟨_,ok⟩ := room
  have room : Funded m s.gates w := ⟨_,ok⟩
  obtain ⟨hit,get,exactly⟩ := indexed ok.index.aligned i j
  rw [get,bind_ok]
  cases hit with
  | some b =>
    refine ⟨s.gates,w,?_,room⟩
    rw [room.hit key ((exactly b).mp rfl)]
    cases b <;> rfl
  | none =>
    have absent : ¬∃ b, Entry s.gates i j b := by
      rintro ⟨b,h⟩
      cases (exactly b).mpr h
    obtain ⟨b,c,run,paid,read⟩ := missing tables inj parents group ok.clear
    rw [← cost] at paid
    obtain ⟨clear,t,put,remains⟩ := room.miss key absent paid
    have answer : b = m.supplied (i,j) := by simp [read,clear,supplied]
    refine ⟨t,c,?_,remains⟩
    simp [run,answer,put,Inputs.missing,key]

theorem blocks (tables : Tables refs.scopes) (inj : Function.Injective spell)
    (ready : Present g refs n) (query : Query s g refs spell m n) (room : Funded m s.gates w) :
    ∃ t c, roles.Selection.blocks s g refs n w = .ok (m.missing n,{s with gates := t},c) ∧
      Funded m t c := by
  rw [roles.Selection.blocks,source ready.place,bind_ok]
  unfold Query at query
  cases raw : written refs.map n with
  | none =>
    simp [original,raw] at query
    exact ⟨s.gates,w,by simp [Inputs.missing,query.1],room⟩
  | some i =>
    simp only [location refs raw,bind_ok]
    cases pos : original refs n with
    | none =>
      simp [pos] at query
      exact ⟨s.gates,w,by simp [Inputs.missing,query.1],room⟩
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
        exact ⟨s.gates,w,by cases closed a.kind <;>
          simp [Inputs.missing,query.1,callable ready,cal],room⟩
      | some id =>
        simp only [cal] at query
        obtain ⟨p,q,d,head,_,req,check⟩ := query
        have contractAt := head.read.1
        cases closedAt : closed a.kind with
        | false =>
          simp [closedAt] at check
          exact ⟨s.gates,w,by simp [Inputs.missing,check],room⟩
        | true =>
          simp only [↓reduceIte,callable ready,cal,bind_ok,contractAt]
          cases p with
          | none =>
            have nd : d = false := req
            simp [nd] at check
            exact ⟨s.gates,w,by simp [Inputs.missing,check],room⟩
          | some p =>
            simp only [req.read,bind_ok]
            cases d
            · simp at check
              exact ⟨s.gates,w,by simp [Inputs.missing,check],room⟩
            simp [closedAt] at check
            exact checked tables inj check room

theorem lifts (tables : Tables refs.scopes) (inj : Function.Injective spell)
    (ready : Present g refs n) (query : Query s g refs spell m n) (room : Funded m s.gates w) :
    ∃ t c, roles.Selection.lifts s g refs n w =
      .ok (!m.missing n && m.required n,{s with gates := t},c) ∧ Funded m t c := by
  have miss := blocks tables inj ready query room
  rw [roles.Selection.lifts,source ready.place,bind_ok]
  unfold Query at query
  cases raw : written refs.map n with
  | none =>
    simp [original,raw] at query
    exact ⟨s.gates,w,by simp [query.2],room⟩
  | some i =>
    simp only [location refs raw,bind_ok]
    cases pos : original refs n with
    | none =>
      simp [pos] at query
      exact ⟨s.gates,w,by simp [query.2,core.option.Option.is_some],room⟩
    | some site =>
      rw [ite_eq_left (show core.option.Option.is_some (some site) = true from rfl)]
      simp only [pos] at query
      obtain ⟨_,_,query⟩ := query
      simp only [callable ready,bind_ok]
      cases cal : callee g refs n with
      | none =>
        simp only [cal] at query
        exact ⟨s.gates,w,by simp [query.2],room⟩
      | some id =>
        simp only [cal] at query
        obtain ⟨_,q,_,head,req,_,_⟩ := query
        simp only [head.read.2,bind_ok]
        cases q with
        | none =>
          have off : m.required n = false := req
          exact ⟨s.gates,w,by simp [off],room⟩
        | some q =>
          simp only [req.read,bind_ok]
          cases on : m.required n
          · exact ⟨s.gates,w,by simp,room⟩
          obtain ⟨t,c,run,ok⟩ := miss
          exact ⟨t,c,by simp [run],ok⟩

end RustM4.Roles
