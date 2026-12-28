import Proofs.M4.RootUpdate
import Proofs.M4.RootReturns

namespace RustM4.Ownership.Deferred

open Aeneas.Std katlang_kernel scope.deferred Access.Root

variable {α β : Type} {root : graph.Instance} {s : scope.Scopes}

theorem observe {call : Result α} {next : α → Result β} {P : β → Prop}
    (h : ∀ a, Returns P (next a)) : Returns P (Aeneas.Std.bind call next) := by
  intro b ok
  obtain ⟨a,_,step⟩ := returned ok
  exact h a b step

theorem combine {call : Result α} {next : α → Result β} {P : β → Prop}
    {Q : α → Prop} (h : Returns Q call)
    (tail : ∀ a, Q a → Returns P (next a)) : Returns P (Aeneas.Std.bind call next) := by
  intro b ok
  obtain ⟨a,hit,step⟩ := returned ok
  exact tail a (h a hit) b step

theorem final {P : α → Prop} {a : α} (h : P a) : Returns P (.ok a) := by
  intro b ok
  cases Result.ok_injective ok
  exact h

private theorem marked (h : RootIndex s root) (region : Usize) :
    Returns (fun t => RootIndex t root) (scope.deferred.Scopes.mark_used s region) :=
  fun _ hit => h.mark region hit

private theorem updated {P : β → Prop} {id : graph.Instance}
    {next : scope.Level × (scope.Level → scope.Scopes) → Result β}
    (h : RootIndex s root)
    (doNext : ∀ (l : scope.Level) (back : scope.Level → scope.Scopes), (∀ v : scope.Level, v.ingress = l.ingress → RootIndex (back v) root) →
      Returns P (next (l,back))) :
    Returns P (Aeneas.Std.bind (scope.Scopes.edit s id) next) := by
  intro b ok
  obtain ⟨⟨l,back⟩,hit,more⟩ := returned ok
  exact doNext l back (h.edit hit) b more

def kept (root : graph.Instance) (a : Clause × scope.Scopes) := RootIndex a.2 root

theorem forwarded (c : Clause) (r : Usize) (n : graph.Name) (h : RootIndex s root) :
    Returns (kept root) (Clause.forward c s r n) := by
  unfold Clause.forward
  repeat' first
    | (refine final ?_; exact h)
    | (refine combine (marked h r) ?_; intro t current; refine observe ?_; intro; refine observe ?_; intro;
        refine final ?_; exact current)
    | (refine observe ?_; port_arg)
    | split
    | simp only [uncurry_apply_pair]

private theorem clause_step {P : β → Prop} {call : Result (Clause × scope.Scopes)}
    {next : Clause × scope.Scopes → Result β} (id : graph.Instance)
    (hit : Returns (kept id) call)
    (tail : ∀ c t, RootIndex t id → Returns P (next (c,t))) :
    Returns P (Aeneas.Std.bind call next) := by
  refine combine hit ?_
  rintro ⟨c,t⟩ h
  exact tail c t h

theorem seeded (c : Clause) (g : graph.Graph) (n : graph.Node) (d : graph.Name)
    (h : RootIndex s root) : Returns (kept root) (Clause.seed c g s n d) := by
  unfold Clause.seed
  refine observe ?_
  rintro (_|site)
  · refine final ?_; exact h
  refine observe ?_
  intro l
  refine observe ?_
  intro o
  refine clause_step root ?_ ?_
  · split
    · refine observe ?_
      intro direct
      refine combine (Q := fun t => RootIndex t root) ?_ ?_
      · split
        · exact final h
        · exact marked h _
      · intro t current
        refine observe ?_
        intro
        refine final ?_
        exact current
    · refine final ?_; exact h
  · intro c1 t current
    refine observe ?_
    intro e
    cases e.term <;> repeat' first
      | (refine final ?_; exact current)
      | (refine observe ?_; port_arg)

theorem body (c : Clause) (g : graph.Graph) (id : graph.Instance) (h : RootIndex s root) :
    Returns (kept root) (Clause.body c g s id) := by
  unfold Clause.body
  refine observe ?_
  intro l
  split
  · refine final ?_; exact h
  split
  · refine final ?_; exact h
  refine updated h ?_
  intro a back keep
  have current := keep { a with reaches := true } rfl
  refine observe ?_
  intro b
  repeat' first
    | (refine final ?_; exact current)
    | (refine clause_step root (forwarded _ _ _ current) ?_; intro _ _ ok; refine observe ?_; intro;
        refine final ?_; exact ok)
    | (refine observe ?_; port_arg)
    | split

theorem expression (c : Clause) (n : graph.Node) (h : RootIndex s root) :
    Returns (kept root) (Clause.expression c s n) := by
  unfold Clause.expression
  refine observe ?_
  rintro ⟨slice,back⟩
  refine observe ?_
  rintro ⟨o,upd⟩
  simp only [uncurry_apply_pair]
  rcases o with _|(_|site)
  · refine final ?_; exact h.same rfl rfl rfl
  · refine final ?_; exact h.same rfl rfl rfl
  dsimp only
  split
  · refine final ?_; exact h.same rfl rfl rfl
  cases site.parent with
  | some p =>
    refine observe ?_
    intro
    refine final ?_; exact h.same rfl rfl rfl
  | none =>
    refine observe ?_
    rintro ⟨pos,mark⟩
    simp only [uncurry_apply_pair]
    refine combine (Q := fun t => RootIndex t root) ?_ ?_
    · split
      · refine updated (h.same rfl rfl rfl) ?_
        intro l put edit
        refine final ?_
        exact edit _ rfl
      · refine final ?_; exact h.same rfl rfl rfl
    · intro t current
      refine observe ?_
      intro src
      refine clause_step root ?_ ?_
      · cases src
        · refine final ?_; exact current
        · refine observe ?_
          intro
          exact forwarded _ _ _ current
      · intro _ _ ok
        refine observe ?_
        intro
        refine final ?_; exact ok

end RustM4.Ownership.Deferred
