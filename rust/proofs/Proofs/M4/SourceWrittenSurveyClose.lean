import Proofs.M4.SourceWrittenSurveyRows
import Proofs.M4.RegionGate

/-! Follow a successful closing pass. A stopped meter cannot restart, so
every unblocked closed body in the order is considered. Only the
assignment check can then skip its written rows. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 SourceChoosing
open SourceScheduledRewriting (Holds)

variable {g h : graph.Graph} {r t : Roles.References} {i : graph.Instance}
  {l : scope.Level} {R : graph.Node → Prop} {W : graph.Instance → Nat}
  {c d e : signature.Selection} {m u : budget.Meter} {f : Roles.Inputs}
  {out : graph.Instance → List graph.Node} {ids : List graph.Instance}

/-- The exact guards at the entry of the closing pass. -/
def Live (g : graph.Graph) (r : Roles.References) (c : signature.Selection)
    (i : graph.Instance) (l : scope.Level) : Prop :=
  r.scopes.levels.val[i.val]? = some l ∧ Lifting.blocked c l.region = false ∧
  ∃ a, g.bodies.val[i.val]? = some a ∧ Roles.closed a.kind = true ∧ a.assignment = none

structure Closed (g : graph.Graph) (r : Roles.References) (h : graph.Graph) (t : Roles.References)
    (f : Roles.Inputs) (out : graph.Instance → List graph.Node) (c d : signature.Selection)
    (ids : List graph.Instance) : Prop where
  entered : Entered r.scopes g d.system
  order : d.system.order = c.system.order
  blocked : Lifting.blocked d = Lifting.blocked c
  rest : ∀ i : graph.Instance, i ∉ ids → d.system.rows.val[i.val]? = c.system.rows.val[i.val]?
  rows : ∀ i ∈ ids, ∀ l, Live g r c i l → Row h t f i l (out i) d

private theorem empty (a : Entered r.scopes g c.system) : Closed g r h t f out c c [] :=
  ⟨a,rfl,rfl,by simp,by simp⟩

private theorem skipped (a : Entered r.scopes g c.system) (off : ∀ l, ¬ Live g r c i l) :
    Closed g r h t f out c c [i] :=
  ⟨a,rfl,rfl,by simp,by simpa using fun l on => (off l on).elim⟩

private theorem combine (a : Closed g r h t f out c d [i]) (b : Closed g r h t f out d e ids) :
    Closed g r h t f out c e (i::ids) := by
  have move {j l} (live : Live g r c j l) : Live g r d j l := by
    unfold Live
    rw [a.blocked]
    exact live
  refine ⟨b.entered,b.order.trans a.order,b.blocked.trans a.blocked,?_,?_⟩
  · intro j miss
    simp only [List.mem_cons,not_or] at miss
    exact (b.rest j miss.2).trans (a.rest j (by simpa using miss.1))
  · intro j mem l live
    by_cases hit : j ∈ ids
    · exact b.rows j hit l (move live)
    obtain rfl := (List.mem_cons.mp mem).resolve_right hit
    unfold Row
    rw [b.rest _ hit]
    exact a.rows _ (by simp) _ live

private theorem active (v : View g r h t) (keep : Holds r.map t.map) (f : Roles.Inputs)
    (planted : Planted g r.scopes r.map R W) (out : graph.Instance → List graph.Node)
    (start : Entered r.scopes g c.system) {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) (shut : Roles.closed a.kind = true)
    (level : r.scopes.levels.val[i.val]? = some l)
    (run : signature.equations.Selection.references c g r.scopes r.facts r.map i m = .ok (d,u)) :
    Closed g r h t f out c d [i] := by
  obtain ⟨change,ys,marks,byRow,valid⟩ := references v keep f planted (out i) start read shut level run
  have sides : d.system.order = c.system.order ∧ d.system.signatures = c.system.signatures ∧
      Lifting.blocked d = Lifting.blocked c := by rw [change.frame]; exact ⟨rfl,rfl,rfl⟩
  have rest : ∀ j : graph.Instance, j ∉ [i] → d.system.rows.val[j.val]? = c.system.rows.val[j.val]? :=
    fun j miss => change.rest j (Ne.symm (by simpa using miss))
  refine ⟨⟨by rw [sides.1]; exact start.all,by rw [sides.1]; exact start.once,?_,
    change.size.trans start.rows,marks.size.trans start.uses,?_,by rw [sides.2.1]; exact start.keys⟩,
    sides.1,sides.2.2,rest,?_⟩
  · intro j key
    unfold Keyed at key
    rw [sides.2.1] at key
    exact start.sole j key
  · intro j vec hit
    by_cases eq : i = j
    · subst j
      rcases byRow vec hit with written | old
      · rw [written]; exact marks.low
      exact start.low i vec old
    rw [change.rest j eq] at hit
    exact start.low j vec hit
  simp only [List.mem_singleton]
  rintro _ rfl l' ⟨atLevel,_,b,body,_,none⟩
  cases Option.some.inj (read.symm.trans body)
  cases Option.some.inj (level.symm.trans atLevel)
  exact valid none

private def action (c : signature.Selection) (g : graph.Graph) (r : Roles.References)
    (m : budget.Meter) (i : graph.Instance) : Result (signature.Selection × budget.Meter) := do
  let b ← signature.equations.closed g i
  if b then
    let l ← scope.Scopes.level r.scopes i
    let no ← signature.Selection.refused c l.region
    if no then .ok (c,m) else
      if core.option.Option.is_none m.failure then
        signature.equations.Selection.references c g r.scopes r.facts r.map i m
      else .ok (c,m)
  else .ok (c,m)

/-- The order of real references calls, including the empty walks.
Every id omitted by the control flow fails a guard. -/
inductive History (g : graph.Graph) (r : Roles.References) :
    signature.Selection → signature.Selection → List graph.Instance → Prop
  | done {c : signature.Selection} : History g r c c []
  | skip {c d : signature.Selection} {i : graph.Instance} {ids : List graph.Instance} (off : ∀ l, ¬ Live g r c i l)
      (tail : History g r c d ids) : History g r c d (i::ids)
  | visit {c d e : signature.Selection} {i : graph.Instance} {ids : List graph.Instance}
      {l : scope.Level} {a : graph.Algorithm} {m u : budget.Meter}
      (start : Entered r.scopes g c.system)
      (read : g.bodies.val[i.val]? = some a) (shut : Roles.closed a.kind = true)
      (level : r.scopes.levels.val[i.val]? = some l)
      (call : signature.equations.Selection.references c g r.scopes r.facts r.map i m = .ok (d,u))
      (clean : u.failure = none) (change : Change c d i)
      (tail : History g r d e ids) : History g r c e (i::ids)

private theorem one (v : View g r h t) (keep : Holds r.map t.map) (f : Roles.Inputs)
    (planted : Planted g r.scopes r.map R W) (out : graph.Instance → List graph.Node)
    (start : Entered r.scopes g c.system) (run : action c g r m i = .ok (d,u)) :
    (d = c ∧ u = m ∧ (m.failure ≠ none ∨ ∀ l, ¬ Live g r c i l)) ∨
      m.failure = none ∧ Closed g r h t f out c d [i] ∧
        (∀ e ids, u.failure = none → History g r d e ids → History g r c e (i::ids)) := by
  unfold action at run
  obtain ⟨b,check,run⟩ := returned run
  unfold signature.equations.closed at check
  obtain ⟨a,found,check⟩ := returned check
  have read := (Admit.body_iff ..).mp found
  have shut : Roles.closed a.kind = b := by
    cases kind : a.kind <;> rw [kind] at check <;> cases Result.ok_injective check <;> rfl
  cases b with
  | false =>
    cases Result.ok_injective run
    refine .inl ⟨rfl,rfl,.inr ?_⟩
    rintro _ ⟨_,_,a',hit,on,_⟩
    cases Option.some.inj (hit.symm.trans read)
    rw [shut] at on
    cases on
  | true =>
    obtain ⟨l,get,run⟩ := returned run
    obtain ⟨no,ask,run⟩ := returned run
    have level := (SourceScheduledTables.level_iff _).mp get
    rw [Lifting.refusal_range] at ask
    cases Result.ok_injective ask
    cases top : Lifting.blocked c l.region with
    | true =>
      rw [top] at run
      cases Result.ok_injective run
      refine .inl ⟨rfl,rfl,.inr ?_⟩
      rintro l' ⟨hit,off,_⟩
      cases Option.some.inj (level.symm.trans hit)
      rw [top] at off
      cases off
    | false =>
      rw [top] at run
      cases fail : m.failure with
      | none =>
        simp only [fail,core.option.Option.is_none,↓reduceIte,Bool.false_eq_true] at run
        exact .inr ⟨rfl,active v keep f planted out start read shut level run,
          fun _ _ clean tail => .visit start read shut level run clean
            (references v keep f planted (out i) start read shut level run).1 tail⟩
      | some x =>
        simp only [fail,core.option.Option.is_none,↓reduceIte,Bool.false_eq_true] at run
        cases Result.ok_injective run
        exact .inl ⟨rfl,rfl,.inl (by simp)⟩

private def fields (a : signature.Selection) (w : budget.Meter) :=
  (a.finished, a.system.units, a.system.equations, a.system.earlier, a.system.uses,
    a.system.signatures, a.system.conflicts, a.system.order, a.system.rows, a.plans,
    a.forms, a.bundles, a.gates, a.cycles, a.answers, a.refusals, a.ranges, a.rounds,
    a.classifications, a.interrupted, w)

private theorem loop (v : View g r h t) (keep : Holds r.map t.map) (f : Roles.Inputs)
    (planted : Planted g r.scopes r.map R W) (out : graph.Instance → List graph.Node)
    (clean : u.failure = none) (ids : List graph.Instance) :
    ∀ c m j, c.system.order.val.drop j.val = ids → Entered r.scopes g c.system →
      signature.equations.Selection.close_loop c g r.scopes r.facts r.map m j = .ok (fields d u) →
      m.failure = none ∧ Closed g r h t f out c d ids ∧ History g r c d ids := by
  induction ids with
  | nil =>
    intro c m j rest start run
    have away : c.system.order.val[j.val]? = none := List.getElem?_eq_none (List.drop_eq_nil_iff.mp rest)
    rw [signature.equations.Selection.close_loop.eq_def] at run
    simp only [deref_val,fetch,away,bind_ok] at run
    rcases d with ⟨_,⟨_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_⟩
    cases Result.ok_injective run
    exact ⟨clean,empty start,.done⟩
  | cons i ids ih =>
    intro c m j rest start run
    have hit : c.system.order.val[j.val]? = some i := by
      have eq := congrArg (fun ys => ys[0]?) rest
      simpa using eq
    have next := follows j (List.getElem?_eq_some_iff.mp hit).choose c.system.order.property
    rw [signature.equations.Selection.close_loop.eq_def] at run
    simp only [deref_val,fetch,hit,bind_ok] at run
    obtain ⟨b,check,run⟩ := returned run
    obtain ⟨⟨d1,m1⟩,call,again⟩ := returned run
    have step : action c g r m i = .ok (d1,m1) := by
      unfold action
      rw [check,bind_ok]
      exact call
    simp only [uncurry_apply_pair,lift,bind_ok] at again
    have follow : c.system.order.val.drop (core.num.Usize.saturating_add j 1#usize).val = ids := by
      rw [next,←List.tail_drop,rest]; rfl
    rcases one v keep f planted out start step with ⟨rfl,rfl,off⟩ | ⟨paid,first,cons⟩
    · obtain ⟨paid,last,tail⟩ := ih _ _ _ follow start again
      have miss := off.resolve_left (not_not.mpr paid)
      exact ⟨paid,combine (skipped start miss) last,.skip miss tail⟩
    obtain ⟨clear,last,tail⟩ := ih d1 m1 _ (by rw [first.order]; exact follow) first.entered again
    exact ⟨paid,combine first last,cons _ _ clear tail⟩

theorem traced (v : View g r h t) (keep : Holds r.map t.map) (f : Roles.Inputs)
    (planted : Planted g r.scopes r.map R W) (out : graph.Instance → List graph.Node)
    (start : Entered r.scopes g c.system)
    (run : signature.equations.Selection.close c g r.scopes r.facts r.map m = .ok (d,u))
    (clean : u.failure = none) :
    m.failure = none ∧ Closed g r h t f out c d c.system.order.val ∧
      History g r c d c.system.order.val := by
  unfold signature.equations.Selection.close at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,steps,run⟩ := returned run
  cases Result.ok_injective run
  exact loop v keep f planted out clean _ c m 0#usize (by simp) start steps

end RustM4.Configured.SourceWrittenSurvey
