import Proofs.M4.SourceWrittenSurveyOrder
import Proofs.M4.SourceSealingRuns
import Proofs.M4.RoleVisit

/-! A cache entry comes from a successful supply test. The argument
uses only reads paid for on the returned run. In particular there is no
reserve for calls that the walker did not make. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership RustM2
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open SourceSealing.Runs
open SourceScheduledSettlement (finishes)

variable {s : scope.Scopes} {g h : graph.Graph} {r : Roles.References}
  {m u : budget.Meter} {c d : signature.Selection} {n : graph.Node}

def Tested (g : graph.Graph) (s : scope.Scopes) (i j : Usize) (b : Bool) : Prop :=
  ∃ m u, scope.Scopes.supplies s g i j m = .ok (b,u) ∧ m.failure = none ∧ u.failure = none

structure Valid (g : graph.Graph) (s : scope.Scopes) (t : Roles.Gates) : Prop where
  aligned : Aligned t
  entries : ∀ i j b, Entry t i j b → Tested g s i j b

private theorem Valid.put {x y : Roles.Gates} {i j b fresh} (v : Valid g s x)
    (test : Tested g s i j b) (call : scope.Index.insert x i j b = .ok (fresh,y)) : Valid g s y := by
  obtain ⟨aligned,origin⟩ := SourceAnswering.entry_inserted v.aligned call
  refine ⟨aligned,fun a k z hit => ?_⟩
  rcases origin a k z hit with old | ⟨rfl,rfl,rfl⟩
  · exact v.entries a k z old
  exact test

private theorem supplies (g s i) : ∀ m k,
    Returns (fun p => p.2.failure = none → m.failure = none) (scope.Scopes.supplies_loop g s i m k) := by
  apply scope.Scopes.supplies_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ m k,
      Returns (fun p => p.2.failure = none → m.failure = none) (loop m k))
  · frame_admissible
  intro loop ih m k p call
  obtain ⟨⟨o,k1⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact id
  | some x =>
    cases kind : x.kind <;> simp only [uncurry_apply_pair,kind] at call
    all_goals try exact ih m k1 p call
    obtain ⟨⟨ok,u⟩,charged,call⟩ := returned call
    obtain ⟨_,actual,later,_⟩ := finishes (SourceChoosing.read_runs m 1#usize)
    cases Result.ok_injective (actual.symm.trans charged)
    intro paid
    apply later.clean
    cases ok with
    | false => cases Result.ok_injective call; assumption
    | true =>
      obtain ⟨opt,_,call⟩ := returned call
      obtain ⟨⟨z,k2,b⟩,select,call⟩ := returned call
      have same : z = u := by
        cases opt
        · cases Result.ok_injective select; rfl
        obtain ⟨_,_,select⟩ := returned select
        cases Result.ok_injective select
        rfl
      subst z
      cases b
      · cases Result.ok_injective call; assumption
      exact ih _ _ p call ‹_›

theorem Tested.clean {i j b} (call : scope.Scopes.supplies s g i j m = .ok (b,u))
    (ok : u.failure = none) : Tested g s i j b := by
  refine ⟨_,_,call,?_,ok⟩
  unfold scope.Scopes.supplies at call
  obtain ⟨k,_,call⟩ := returned call
  exact supplies g s i m k _ call ok

theorem Tested.answer {i j b} {spell : Spell} {f : Roles.Inputs} (test : Tested g r.scopes i j b)
    (tables : Tables r.scopes) (inj : Function.Injective spell)
    (check : Roles.Check g r.scopes spell f n i j) : b = f.supplied (i,j) := by
  obtain ⟨m,u,call,clean,paid⟩ := test
  obtain ⟨_,levels,xs,parents,group,supplied,_⟩ := check
  obtain ⟨_,_,ran,_,answer⟩ := Roles.missing tables inj parents group clean
  cases Result.ok_injective (ran.symm.trans call)
  simpa only [paid,Option.isNone_none,Bool.true_and,supplied] using answer

namespace Gates

/-- Compose two actual returns along the selection and meter projections. -/
def Flow (g : graph.Graph) (s : scope.Scopes) (c : signature.Selection) (m : budget.Meter)
    (d : signature.Selection) (u : budget.Meter) : Prop :=
  u.failure = none → m.failure = none ∧ (Valid g s c.gates → Valid g s d.gates)

private theorem Flow.refl (c m) : Flow g s c m c m := fun clean => ⟨clean,id⟩

private theorem Flow.trans {e w} (a : Flow g s c m d u) (b : Flow g s d u e w) : Flow g s c m e w := by
  intro clean
  obtain ⟨paid,later⟩ := b clean
  obtain ⟨first,next⟩ := a paid
  exact ⟨first,later ∘ next⟩

class Clock (α : Type) where
  meter : α → budget.Meter

instance : Clock budget.Meter := ⟨id⟩
instance {β : Type} : Clock (budget.Meter × β) := ⟨Prod.fst⟩
instance (priority := low) {α β : Type} [Clock β] : Clock (α × β) :=
  ⟨fun p => Clock.meter p.2⟩

abbrev Tracked (g : graph.Graph) (s : scope.Scopes) (c : signature.Selection) (m : budget.Meter)
    {α : Type} [Leaves α] [Clock α] (call : Result α) : Prop :=
  Returns (fun p => Flow g s c m (Leaves.last p) (Clock.meter p)) call

variable {α β : Type}

private theorem finish [Leaves α] [Clock α] {p : α}
    (ok : Flow g s c m (Leaves.last p) (Clock.meter p)) : Tracked g s c m (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact ok

private theorem skip [Leaves β] [Clock β] {call : Result α} {k : α → Result β}
    (tail : ∀ a, Tracked g s c m (k a)) : Tracked g s c m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,_,rest⟩ := returned run
  exact tail a p rest

private theorem chain [Leaves α] [Clock α] [Leaves β] [Clock β] {call : Result α} {k : α → Result β}
    (first : Tracked g s c m call)
    (tail : ∀ a, Tracked g s (Leaves.last a) (Clock.meter a) (k a)) :
    Tracked g s c m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,step,rest⟩ := returned run
  exact (first a step).trans (tail a p rest)

local macro "follow" : tactic => `(tactic| first
  | (apply finish; exact fun clean => ⟨clean,id⟩)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | simp only [Access.Placement.Pass.uncurryPair]
  | dsimp only
  | split)

theorem blocks (c g r n m) : Tracked g r.scopes c m (signature.roles.Selection.blocks c g r n m) := by
  intro p run
  unfold signature.roles.Selection.blocks at run
  obtain ⟨a,_,run⟩ := returned run
  cases a with
  | none => cases Result.ok_injective run; exact Flow.refl _ _
  | some raw =>
    obtain ⟨b,_,run⟩ := returned run
    cases b with
    | none => cases Result.ok_injective run; exact Flow.refl _ _
    | some place =>
      obtain ⟨b,_,run⟩ := returned run
      cases b with
      | false => cases Result.ok_injective run; exact Flow.refl _ _
      | true =>
        obtain ⟨o,_,run⟩ := returned run
        cases o with
        | none => cases Result.ok_injective run; exact Flow.refl _ _
        | some i =>
          obtain ⟨o,_,run⟩ := returned run
          cases o with
          | none => cases Result.ok_injective run; exact Flow.refl _ _
          | some ps =>
            obtain ⟨b,_,run⟩ := returned run
            cases b with
            | false => cases Result.ok_injective run; exact Flow.refl _ _
            | true =>
              obtain ⟨o,_,run⟩ := returned run
              cases o with
              | some b => cases Result.ok_injective run; exact Flow.refl _ _
              | none =>
                obtain ⟨⟨x,w⟩,test,run⟩ := returned run
                obtain ⟨⟨fresh,y⟩,put,run⟩ := returned run
                cases Result.ok_injective run
                intro clean
                have valid := Tested.clean test clean
                refine ⟨?_,fun old => old.put valid put⟩
                unfold scope.Scopes.supplies at test
                obtain ⟨k,_,test⟩ := returned test
                exact supplies _ _ _ _ _ _ test clean

private theorem lifts (c g r n m) : Tracked g r.scopes c m (signature.roles.Selection.lifts c g r n m) := by
  unfold signature.roles.Selection.lifts
  repeat' first | apply blocks | follow

theorem breaks (c g r n a m) :
    Tracked g r.scopes c m (signature.roles.Selection.breaks_positions c g r n a m) := by
  unfold signature.roles.Selection.breaks_positions
  repeat' first | apply lifts | follow

private theorem receiver (c g r n a b m) :
    Tracked g r.scopes c m (signature.roles.Selection.receiver_known c g r n a b m) := by
  unfold signature.roles.Selection.receiver_known
  repeat' first | apply breaks | follow

private theorem quiet [Leaves α] [Leaves β] [Clock β] {call : Result α} {k : α → Result β}
    (first : Tells (fun x y => y.gates = x.gates) c call)
    (tail : ∀ a, Tracked g s (Leaves.last a) m (k a)) :
    Tracked g s c m (Aeneas.Std.bind call k) := by
  intro p run
  obtain ⟨a,step,rest⟩ := returned run
  apply Flow.trans _ (tail a p rest)
  exact fun clean => ⟨clean,fun v => (first a step).symm ▸ v⟩

private instance : Chained (fun x y => y.gates = x.gates) := ⟨fun a b => b.trans a⟩

theorem edge (c g r n q p m) :
    Tracked g r.scopes c m (signature.roles.Selection.edge c g r n q p m) := by
  unfold signature.roles.Selection.edge
  dsimp only
  apply skip
  intro route
  apply skip
  rintro ⟨_,_⟩
  apply quiet
  · repeat' first | (apply finished; rfl) | run_step
  rintro ⟨_,_⟩
  repeat' first | apply receiver | follow

theorem visit (c g r n a p m) :
    Tracked g r.scopes c m (signature.roles.Selection.visit c g r n a p m) := by
  unfold signature.roles.Selection.visit
  repeat' first | apply blocks | apply edge | follow

theorem walk_loop (g s f t) : ∀ pending c order m,
    Tracked g s c m (signature.roles.Selection.walk_loop pending c g s f t order m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ pending c order m, Tracked g s c m (loop pending c order m))
  · frame_admissible
  intro loop ih pending c order m
  dsimp only
  repeat' first | apply ih | apply breaks | apply visit | follow

theorem walk (c g r p order m) :
    Tracked g r.scopes c m (signature.roles.Selection.walk c g r p order m) := by
  unfold signature.roles.Selection.walk
  repeat' first | apply walk_loop | follow

theorem rows (g s f t i) : ∀ c m order n,
    Tracked g s c m (signature.equations.Selection.references_loop0 c g s f t i m order n) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ c m order n, Tracked g s c m (loop c m order n))
  · frame_admissible
  intro loop ih c m order n
  dsimp only
  repeat' first | apply ih | apply walk | follow

theorem references (c g s f t i m) :
    Tracked g s c m (signature.equations.Selection.references c g s f t i m) := by
  unfold signature.equations.Selection.references
  repeat' first | apply rows | follow

private theorem surveyed (g s f t) : ∀ it c m,
    Tracked g s c m (signature.equations.Selection.survey_loop it c g s f t m) := by
  apply signature.equations.Selection.survey_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ it c m, Tracked g s c m (loop it c m))
  · frame_admissible
  intro loop ih it c m
  dsimp only
  repeat' first | apply ih | apply references | follow

theorem survey (c g s f t keys m) :
    Tracked g s c m (signature.equations.Selection.survey c g s f t keys m) := by
  unfold signature.equations.Selection.survey
  repeat' first | apply surveyed | follow

end Gates
end RustM4.Configured.SourceWrittenSurvey
