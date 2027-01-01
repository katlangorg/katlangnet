import Proofs.M4.SourceScheduledReportsPlaces
import Proofs.M4.SourceScheduledReportsSave
import Proofs.M4.PlacementFrame
import Proofs.M4.SourceChoosingOrders

/-! The rewrite only adds expressions and changes the rows of bodies. What a
body declares and what it opens stay the same. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via Ground)
open Access.Placement (retained Stable)

local infixl:65 (priority := high) " + " => HAdd.hAdd

theorem ahead {α : Type} {xs ys : List α} (pre : xs <+: ys) {n : Nat} {x : α}
    (read : xs[n]? = some x) : ys[n]? = some x := by
  obtain ⟨t,rfl⟩ := pre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem again {α β : Type} {m : Result α} {f g : α → Result β}
    (same : ∀ a, m = .ok a → f a = g a) : Aeneas.Std.bind m f = Aeneas.Std.bind m g := by
  cases m using Result.cases with
  | ret a => rw [bind_ok,bind_ok]; exact same a rfl
  | vis i k =>
    cases i
    have none : k = PEmpty.elim := funext fun o => o.elim
    subst none
    exact (bind_fail ..).trans (bind_fail ..).symm
  | div => simp

variable {g h p : graph.Graph} {s : scope.Scopes} {t u : overlay.Map}

/-- A body read from both programs has the same members, clauses and origin. -/
theorem body_same (same : Stable g h) (i : graph.Instance) :
    (∃ a b, graph.Graph.body g i = .ok a ∧ graph.Graph.body h i = .ok b ∧
      retained b = retained a) ∨
    (graph.Graph.body g i = .fail .panic ∧ graph.Graph.body h i = .fail .panic) := by
  have eq := congrArg (fun xs => xs[i.val]?) same.fields
  simp only [List.getElem?_map] at eq
  simp only [graph.Graph.body,fetch,deref_val,bind_ok]
  cases one : g.bodies.val[i.val]? with
  | none =>
    rw [one,Option.map_none,Option.map_eq_none_iff] at eq
    rw [eq]
    exact .inr ⟨rfl,rfl⟩
  | some a =>
    rw [one,Option.map_some] at eq
    obtain ⟨b,two,fields⟩ := Option.map_eq_some_iff.mp eq
    rw [two]
    exact .inl ⟨a,b,rfl,rfl,fields⟩

private theorem property_same (same : Stable g h) (m : graph.Member) :
    graph.Graph.property h m = graph.Graph.property g m := by
  unfold graph.Graph.property
  rw [same.members]

private theorem named_same (same : Stable g h) (xs : List graph.Member) :
    ∀ (it : core.slice.iter.Iter graph.Member) (v : alloc.vec.Vec scope.Inner), Rest it xs →
      scope.named_loop it h v = scope.named_loop it g v := by
  induction xs with
  | nil =>
    intro it v rest
    rw [scope.named_loop.eq_def it h,scope.named_loop.eq_def it g,exhausted rest,bind_ok,bind_ok]
    simp only [uncurry_apply_pair]
  | cons m xs ih =>
    intro it v rest
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    rw [scope.named_loop.eq_def it h,scope.named_loop.eq_def it g,get,bind_ok,bind_ok]
    simp only [uncurry_apply_pair,property_same same]
    refine again fun q _ => ?_
    rcases body_same same q.body with ⟨a,b,one,two,fields⟩ | ⟨one,two⟩
    · have kept := congrArg graph.Algorithm.assignment fields
      change b.assignment = a.assignment at kept
      rw [one,two,bind_ok,bind_ok,kept]
      refine again fun ⟨it',flag⟩ found => ?_
      have : it' = next := by
        split at found
        · cases Result.ok_injective found; rfl
        obtain ⟨_,_,found⟩ := returned found
        cases Result.ok_injective found; rfl
      subst this
      cases flag <;> simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      · exact again fun w _ => ih _ _ tail
      exact ih _ _ tail
    rw [one,two,bind_fail,bind_fail]

theorem declared_same (same : Stable g h) (i : graph.Instance) :
    scope.declared h i = scope.declared g i := by
  unfold scope.declared scope.named
  rcases body_same same i with ⟨a,b,one,two,fields⟩ | ⟨one,two⟩
  · have props := congrArg graph.Algorithm.properties fields
    have arms := congrArg graph.Algorithm.arms fields
    change b.properties = a.properties at props
    change b.arms = a.arms at arms
    simp only [one,two,bind_ok,props,arms]
    obtain ⟨it,run,rest⟩ := finishes (SourceScheduledSettlement.iter_runs a.properties)
    rw [run,bind_ok,bind_ok,named_same same _ it _ rest]
  simp only [one,two,bind_fail]

private theorem opened_loop_same (nodes : g.nodes.val <+: h.nodes.val) (xs : List graph.Node) :
    ∀ (it : core.slice.iter.Iter graph.Node) (v : alloc.vec.Vec scope.Inner), Rest it xs →
      (∀ n ∈ xs, n.val < g.nodes.val.length) →
      scope.Scopes.opened_loop it s h v = scope.Scopes.opened_loop it s g v := by
  induction xs with
  | nil =>
    intro it v rest _
    rw [scope.Scopes.opened_loop.eq_def it s h,scope.Scopes.opened_loop.eq_def it s g,exhausted rest,bind_ok,bind_ok]
    simp only [uncurry_apply_pair]
  | cons n xs ih =>
    intro it v rest low
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have onward := fun w => ih next w tail fun k hit => low k (List.mem_cons_of_mem _ hit)
    have read := List.getElem?_eq_getElem (low n List.mem_cons_self)
    rw [scope.Scopes.opened_loop.eq_def it s h,scope.Scopes.opened_loop.eq_def it s g,get,
      bind_ok,bind_ok]
    simp only [uncurry_apply_pair,(Admit.expr_iff ..).mpr read,
      (Admit.expr_iff ..).mpr (ahead nodes read),bind_ok]
    split
    case h_9 =>
      refine again fun o _ => ?_
      refine again fun ⟨it',flag⟩ found => ?_
      have : it' = next := by
        split at found
        · cases Result.ok_injective found; rfl
        obtain ⟨_,_,found⟩ := returned found
        cases Result.ok_injective found; rfl
      subst this
      cases flag <;> simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      · exact onward v
      exact again fun w _ => onward w
    all_goals exact onward v

theorem opened_same (nodes : g.nodes.val <+: h.nodes.val)
    (low : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, n.val < g.nodes.val.length)
    (i : graph.Instance) : scope.Scopes.opened s h i = scope.Scopes.opened s g i := by
  unfold scope.Scopes.opened
  refine again fun l found => ?_
  have hit := List.mem_of_getElem? ((SourceScheduledTables.level_iff _).mp found)
  dsimp only
  obtain ⟨it,run,rest⟩ := finishes (SourceScheduledSettlement.iter_runs l.occurrences)
  rw [run,bind_ok,bind_ok,opened_loop_same nodes _ it _ rest (low l hit)]

end RustM4.Configured.SourceScheduledReports
