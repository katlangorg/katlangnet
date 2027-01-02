import Proofs.M4.SourceBodyReserve

/-! The rewrite pass starts a body only after a successful spend.
It still converts aliases following a failed body. That conversion
edits a body in place. No later body can follow an unpaid visit. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2 SourceScheduledReadings
open RustM4.Applied (State Process Facts scan)

variable {a z : State} {env : scope.Scopes} {sel : signature.Selection}
  {facts : Facts} {i : graph.Instance} {ids : List graph.Instance}
  {it : Iter graph.Instance} {later : Nat}

def Sites (env : scope.Scopes) : List graph.Instance → Nat
  | [] => 0
  | i :: ids =>
    (match env.levels.val[i.val]? with
     | some l => l.written.val.length + 1
     | none => 0) + Sites env ids

/-- Only installations preceded by an actual pass prefix are in scope. -/
def Reached (env : scope.Scopes) (facts : Facts) (sel : signature.Selection)
    (a : State) (ids : List graph.Instance) : Prop :=
  ∀ prior i rest, ids = prior ++ i :: rest → ∀ u l t,
    Process env facts sel a prior u → env.levels.val[i.val]? = some l →
    Lifting.blocked sel l.region = false →
    budget.Meter.spend u.meter 1#usize = .ok (true,t) →
    Reserve u → AfterInstall env sel i {u with meter := t}

theorem source_alias_extent {g h m} (run : rewrite.alias g m facts sel i = .ok h) :
    extent h = extent g ∧ h.patterns = g.patterns := by
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x := by
    rw [rewrite.alias] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨x,found,_⟩ := returned run
    exact ⟨x,(Admit.body_iff ..).mp found⟩
  rcases Transport.publish read run with rfl | ⟨_,_,_,_,edit⟩
  · exact ⟨rfl,rfl⟩
  have keep := congrArg graph.Graph.patterns edit.arena
  change extent {h with bodies := g.bodies} = extent g ∧ _
  exact ⟨congrArg extent edit.arena,keep⟩

theorem Remaining.forget {n} (h : Remaining a n) (le : later ≤ n) : Remaining a later :=
  ⟨h.1,by have := h.2; omega⟩

theorem source_scan_space (pending : Rest it ids)
    (run : scan env facts sel it a = .ok (z.program,z.map,z.meter,z.log))
    (start : Remaining a (Sites env ids)) (count : Sites env ids ≤ 33554432)
    (path : Reached env facts sel a ids) :
    extent z.program ≤ 3107979280 + 2 * Sites env ids ∧
    (z.meter.failure = none → Remaining z 0 ∧
      extent z.program + a.meter.storage.val ≤
        extent a.program + z.meter.storage.val + 2 * Sites env ids) := by
  induction ids generalizing it a with
  | nil =>
    rw [scan,rewrite.prepared_loop,exhausted pending,bind_ok] at run
    cases a
    cases z
    cases Result.ok_injective run
    have := start.reserve.start
    simp only [Sites] at *
    exact ⟨by omega,fun _ => ⟨start,by omega⟩⟩
  | cons i ids ih =>
    obtain ⟨next,get,tail⟩ := RustM2.more pending
    rw [scan,rewrite.prepared_loop,get,bind_ok] at run
    obtain ⟨level,read,run⟩ := returned run
    have atI : env.levels.val[i.val]? = some level := by
      simp only [scope.Scopes.level,fetch,bind_ok] at read
      cases h : env.levels.val[i.val]? <;> simp [h] at read
      exact congrArg some read
    have eq : Sites env (i :: ids) = level.written.val.length + 1 + Sites env ids := by
      rw [Sites,atI]
    rw [eq] at start count ⊢
    rw [Lifting.refusal_range,bind_ok] at run
    by_cases stop : Lifting.blocked sel level.region = true
    · simp only [stop,↓reduceIte] at run
      have rest : Reached env facts sel a ids := by
        intro prior j after same u l t earlier
        exact path (i::prior) j after (by rw [same]; rfl) u l t (.skipped atI stop earlier)
      obtain ⟨bound,ok⟩ := ih tail run (start.forget (by omega)) (by omega) rest
      refine ⟨by omega,fun clear => ?_⟩
      obtain ⟨paid,use⟩ := ok clear
      exact ⟨paid,by omega⟩
    rw [ite_eq_right stop] at run
    obtain ⟨⟨paid,t⟩,spend,run⟩ := returned run
    have live : Lifting.blocked sel level.region = false := by simpa using stop
    cases paid
    · have off := (Applied.failed spend).1
      have same := Result.ok_injective run
      simp only [Prod.mk.injEq] at same
      have free := start.reserve.start
      rw [← same.1,← same.2.2.1]
      exact ⟨by omega,fun clear => by simp [clear] at off⟩
    obtain ⟨⟨r,g,m,b⟩,body,run⟩ := returned run
    obtain ⟨u,changed,run⟩ := returned run
    have age : Aged a.meter t := (Limit.budget_Meter_spend ..).run _ spend
    have opened : Remaining {a with meter := t} (level.written.val.length + 1 + Sites env ids) :=
      start.next age (Nat.add_le_add_left age.spent _)
    have install := path [] i ids rfl a level t .nil atI live spend start.reserve
    let final : State := ⟨g,m,b,r⟩
    obtain ⟨p,cost,_,price,add,small,_,clean⟩ :=
      source_body_budget (a := {a with meter := t}) (z := final) read body opened count install
    have same := (source_alias_extent changed).1
    change extent g = extent p + cost at add
    cases h : b.failure with
    | some e =>
      simp only [core.option.Option.is_some,h] at run
      have done := Result.ok_injective run
      simp only [Prod.mk.injEq] at done
      rw [← done.1,← done.2.2.1]
      exact ⟨by omega,fun clear => by simp [h] at clear⟩
    | none =>
      simp only [core.option.Option.is_some,h] at run
      obtain ⟨left,use⟩ := clean h
      have available : Remaining ⟨u,m,b,r⟩ (Sites env ids) := by
        refine ⟨left.1,?_⟩
        change extent u + _ + _ ≤ _
        rw [same]
        exact left.2
      have rest : Reached env facts sel ⟨u,m,b,r⟩ ids := by
        intro prior j after eq v l w earlier
        exact path (i::prior) j after (by rw [eq]; rfl) v l w
          (.cons atI live spend body changed earlier)
      obtain ⟨bound,ok⟩ := ih tail (a := ⟨u,m,b,r⟩) run available (by omega) rest
      refine ⟨by omega,fun clear => ?_⟩
      obtain ⟨enough,paid⟩ := ok clear
      change extent z.program + b.storage.val ≤ extent u + z.meter.storage.val + 2 * Sites env ids at paid
      change extent g + t.storage.val ≤ extent a.program + b.storage.val + cost at use
      have spent := age.spent
      exact ⟨enough,by omega⟩

end RustM4.Configured.SourceGraphRoom
