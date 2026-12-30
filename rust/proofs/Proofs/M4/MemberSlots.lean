import Proofs.M4.ListedMembers

/-! A declaration always appends the previous length of the member
table. All earlier property slots address that table already. It follows
that if each vector began distinct, every later vector stays distinct.
This allows different members to share a spelling. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

abbrev Distinct (g : graph.Graph) : Prop :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a → a.properties.val.Nodup

namespace Tracking

abbrev State (base g : graph.Graph) : Prop := Listed g ∧ (Distinct base → Distinct g)

abbrev Builds (base : graph.Graph) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => State base (Output.arena p)) call

variable {base g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem projected {α} [Output α] {call : Result α} (run : Builds base call) :
    Built call := fun x hit => (run x hit).1

theorem initial {g} (call : graph.Graph.empty = .ok g) : Distinct g := by
  unfold graph.Graph.empty at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  intro i a hit
  change ([] : List graph.Algorithm)[i.val]? = some a at hit
  simp at hit

private theorem update_slots (edit : graph.Graph.edit g i = .ok (a,back))
    (prior : State base g) (b : graph.Algorithm) (preserves : b.properties = a.properties) :
    State base (back b) := by
  refine ⟨updated edit prior.1 b preserves,?_⟩
  obtain ⟨hit,rfl⟩ := slotOf edit
  intro start j x read
  by_cases same : j = i
  · subst j
    cases Option.some.inj (read.symm.trans (Lowering.put_self hit b))
    rw [preserves]
    exact prior.2 start i a hit
  rw [Lowering.put_other _ same] at read
  exact prior.2 start _ _ read

theorem slot {k} (prior : State base g) : Builds base (graph.Graph.slot g k) := by
  rintro ⟨id,u⟩ call
  refine ⟨PropertyOwners.slot prior.1 _ call,?_⟩
  unfold graph.Graph.slot graph.Graph.fresh at call
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  intro start j x read
  change v.val[j.val]? = some x at read
  rw [Host.pushedAny push] at read
  by_cases inside : j.val < g.bodies.val.length
  · rw [List.getElem?_append_left inside] at read
    exact prior.2 start _ _ read
  rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at read
  have mem := List.mem_of_getElem? read
  rw [List.mem_singleton] at mem
  subst x
  exact List.nodup_nil

theorem declare {p} (prior : State base g) : Builds base (graph.Graph.declare g p) := by
  rintro ⟨m,u⟩ run
  refine ⟨PropertyOwners.declare prior.1 _ run,?_⟩
  rw [graph.Graph.declare] at run
  obtain ⟨v,add,run⟩ := returned run
  obtain ⟨⟨b,put⟩,edit,run⟩ := returned run
  obtain ⟨w,append,run⟩ := returned run
  obtain ⟨read,rfl⟩ := slotOf edit
  cases Result.ok_injective run
  intro start j x atBody
  by_cases same : j = p.owner
  · subst j
    cases Option.some.inj (atBody.symm.trans (Lowering.put_self read {b with properties := w}))
    change w.val.Nodup
    have old := prior.2 start p.owner b read
    simp [Host.pushedAny append,List.nodup_append,old]
    intro k mem eq
    obtain ⟨q,hit,_⟩ := prior.1.2 _ _ read _ mem
    have limit := (List.getElem?_eq_some_iff.mp hit).choose
    exact (Nat.ne_of_lt limit) eq
  change (Lowering.put {g with members := v} p.owner {b with properties := w}).bodies.val[j.val]? =
    some x at atBody
  rw [Lowering.put_other _ same] at atBody
  exact prior.2 start j x atBody

variable {α β : Type}

theorem skip [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Builds base (k a)) : Builds base (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

theorem carry [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Builds base m) (tail : ∀ a, State base (Output.arena a) → Builds base (k a)) :
    Builds base (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact tail a (first a call) v step

theorem modify [Output β] {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (old : State base g)
    (tail : ∀ (a : graph.Algorithm) (back : graph.Algorithm → graph.Graph),
      (∀ x : graph.Algorithm, x.properties = a.properties → State base (back x)) → Builds base (k (a,back))) :
    Builds base (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (update_slots call old) v step

theorem finish [Output α] (a : α) (ok : State base (Output.arena a)) :
    Builds base (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact ok

theorem failed [Output α] (e : Error) : Builds base (Result.fail e : Result α) := by
  simp [Builds,Returns]

private theorem restore {x y : graph.Algorithm}
    (saved : ∀ a : graph.Algorithm, a.properties = y.properties → State base (back a))
    (same : x.properties = y.properties) : State base (back x) :=
  saved x same

scoped macro "owner_fact" : tactic => `(tactic|
  first | assumption | (eapply restore; assumption; rfl))

scoped macro "owner_step" : tactic => `(tactic|
  first
  | apply Tracking.failed
  | (apply Tracking.finish; owner_fact)
  | (apply Tracking.modify; owner_fact; intro; intro; intro)
  | (apply Tracking.carry; rotate_left; port_arg; intro)
  | (apply Tracking.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair,Function.uncurry])

end Tracking

end RustM4.SourceImage.PropertyOwners
