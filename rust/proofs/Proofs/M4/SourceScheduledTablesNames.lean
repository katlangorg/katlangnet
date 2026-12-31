import Proofs.M4.ListedMembers
import Proofs.M4.SourceScheduledTablesWords

/-! Follow the member names through the document translation. Only a
declaration extends the member table, and its name was interned before.
Rows, links and patterns change neither table. A clause family keeps the
empty output it was reserved with, and translation makes no alias. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Access.Placement.Pass Access.Root

/-- A clause family keeps its reserved empty output, and no body is an alias. -/
def Direct (a : graph.Algorithm) : Prop :=
  (a.kind = .Family → a.output = 0#usize) ∧ ∀ n x y, a.kind ≠ .Alias n x y

/-- The bound protects a name that a later declaration still needs. -/
def State (b : Nat) (g : graph.Graph) : Prop :=
  b ≤ g.names.words.val.length ∧ Words.Indexed g.names ∧
    (∀ p ∈ g.members.val, p.name.val < g.names.words.val.length) ∧
    ∀ a ∈ g.bodies.val, Direct a

/-- A body that is still to be filled in is not a clause family. -/
def Held (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∀ a, g.bodies.val[i.val]? = some a → a.kind ≠ .Family

abbrev Builds (b : Nat) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => State b (Output.arena p)) call

section

variable {g u : graph.Graph} {i : graph.Instance} {b c : Nat} {α β : Type}

theorem State.weaken (h : State c g) (le : b ≤ c) : State b g := ⟨le.trans h.1,h.2⟩

theorem State.names {m} (h : State b g) (grow : Grown g.names m) :
    State b {g with names := m} :=
  ⟨h.1.trans grow.size,grow.index,fun p hit => (h.2.2.1 p hit).trans_le grow.size,h.2.2.2⟩

theorem State.key {m} {k : graph.Name} (h : State b g)
    (step : Grown g.names m ∧ k.val < m.words.val.length) :
    State (max b (k.val+1)) {g with names := m} := by
  refine ⟨?_,(h.names step.1).2⟩
  have := (h.names step.1).1
  have := step.2
  change b ≤ m.words.val.length at *
  change max b (k.val+1) ≤ m.words.val.length
  omega

private theorem reserved {k u} (prior : State b g) (link : ∀ n x y, k ≠ .Alias n x y)
    (call : graph.Graph.slot g k = .ok (i,u)) : State b u ∧ (k ≠ .Family → Held u i) := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added := Host.pushedAny push
  refine ⟨⟨prior.1,prior.2.1,prior.2.2.1,?_⟩,?_⟩
  · intro a hit
    change a ∈ table.val at hit
    rw [added,List.mem_append,List.mem_singleton] at hit
    rcases hit with old | rfl
    · exact prior.2.2.2 a old
    exact ⟨fun _ => rfl,link⟩
  intro other a read
  change table.val[g.bodies.val.length]? = some a at read
  rw [added,List.getElem?_concat_length] at read
  cases Option.some.inj read
  exact other

theorem slot {k} (link : ∀ n x y, k ≠ .Alias n x y) (prior : State b g) :
    Builds b (graph.Graph.slot g k) :=
  fun (_,_) call => (reserved prior link call).1

theorem edited {a back} (prior : State b g) (call : graph.Graph.edit g i = .ok (a,back)) :
    Direct a ∧ ∀ x : graph.Algorithm, Direct x → State b (back x) := by
  obtain ⟨found,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨prior.2.2.2 a (List.mem_of_getElem? found),?_⟩
  intro x fit
  refine ⟨prior.1,prior.2.1,prior.2.2.1,?_⟩
  intro y hit
  rw [Lowering.put,RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact prior.2.2.2 y old
  exact fit

theorem restore {back : graph.Algorithm → graph.Graph} {x : graph.Algorithm}
    (saved : ∀ x : graph.Algorithm, Direct x → State b (back x)) (fit : Direct x) :
    State b (back x) := saved x fit

theorem refill {back : graph.Algorithm → graph.Graph} {a x : graph.Algorithm}
    (saved : ∀ x : graph.Algorithm, x.kind = a.kind → State b (back x)) (same : x.kind = a.kind) :
    State b (back x) := saved x same

theorem Held.along (same : u.bodies = g.bodies) (h : Held g i) : Held u i := by
  rw [Held,same]
  exact h

theorem declare {p} (prior : State b g) (low : p.name.val < b) :
    Builds b (graph.Graph.declare g p) := by
  rintro ⟨_,u⟩ call
  unfold graph.Graph.declare at call
  obtain ⟨table,add,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added : State b {g with members := table} := by
    refine ⟨prior.1,prior.2.1,?_,prior.2.2.2⟩
    intro q hit
    change q ∈ table.val at hit
    rw [Host.pushedAny add,List.mem_append,List.mem_singleton] at hit
    rcases hit with old | rfl
    · exact prior.2.2.1 q old
    exact low.trans_le prior.1
  exact (edited added edit).2 _ (edited added edit).1

theorem skip [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Builds b (k a)) : Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

theorem carry [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Builds c m) (tail : ∀ a, State c (Output.arena a) → Builds b (k a)) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact tail a (first a call) v step

theorem keep [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Builds b m) (tail : ∀ a, State b (Output.arena a) → Builds b (k a)) :
    Builds b (Aeneas.Std.bind m k) := carry first tail

theorem naming [Output β] {m : Result (graph.Name × graph.Names)}
    {k : graph.Name × graph.Names → Result β}
    (call : Words.Indexed g.names → ∀ i u, m = .ok (i,u) →
      Grown g.names u ∧ i.val < u.words.val.length) (prior : State c g)
    (tail : ∀ i u, State (max c (i.val+1)) {g with names := u} → Builds b (k (i,u))) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨⟨i,u⟩,run,step⟩ := returned get
  exact tail i u (prior.key (call prior.2.1 i u run)) v step

theorem growing [Output β] {m : Result (α × graph.Names)}
    {k : α × graph.Names → Result β}
    (call : Words.Indexed g.names → ∀ a u, m = .ok (a,u) → Grown g.names u) (prior : State c g)
    (tail : ∀ a u, State c {g with names := u} → Builds b (k (a,u))) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨⟨a,u⟩,run,step⟩ := returned get
  exact tail a u (prior.names (call prior.2.1 a u run)) v step

theorem leading [Output β] {m : Result (graph.Names × α)}
    {k : graph.Names × α → Result β}
    (call : Words.Indexed g.names → ∀ u a, m = .ok (u,a) → Grown g.names u) (prior : State c g)
    (tail : ∀ u a, State c {g with names := u} → Builds b (k (u,a))) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨⟨u,a⟩,run,step⟩ := returned get
  exact tail u a (prior.names (call prior.2.1 u a run)) v step

theorem modify [Output β] {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (prior : State c g)
    (tail : ∀ (a : graph.Algorithm) (back : graph.Algorithm → graph.Graph),
      Direct a → (∀ x : graph.Algorithm, Direct x → State c (back x)) → Builds b (k (a,back))) :
    Builds b (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,back⟩,call,step⟩ := returned get
  exact tail a back (edited prior call).1 (edited prior call).2 v step

/-- Reserve a body whose fields are written before the next declaration. -/
theorem reserve [Output β] {d} {k : graph.Instance × graph.Graph → Result β}
    (other : d ≠ .Family) (link : ∀ n x y, d ≠ .Alias n x y) (prior : State c g)
    (tail : ∀ i u, State c u → Held u i → Builds b (k (i,u))) :
    Builds b (Aeneas.Std.bind (graph.Graph.slot g d) k) := by
  intro v get
  obtain ⟨⟨i,u⟩,call,step⟩ := returned get
  exact tail i u (reserved prior link call).1 ((reserved prior link call).2 other) v step

theorem through [Output β] {m : Result (α × graph.Graph)} {k : α × graph.Graph → Result β}
    (first : Builds c m) (same : ∀ a u, m = .ok (a,u) → u.bodies = g.bodies)
    (tail : ∀ a u, State c u → u.bodies = g.bodies → Builds b (k (a,u))) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨⟨a,u⟩,call,step⟩ := returned get
  exact tail a u (first (a,u) call) (same a u call) v step

theorem fill [Output β] {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (held : Held g i) (prior : State c g)
    (tail : ∀ (a : graph.Algorithm) (back : graph.Algorithm → graph.Graph),
      (∀ x : graph.Algorithm, x.kind = a.kind → State c (back x)) → Builds b (k (a,back))) :
    Builds b (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,back⟩,call,step⟩ := returned get
  have other := held a (SourceImage.PropertyOwners.slotOf call).1
  refine tail a back (fun x same => (edited prior call).2 x ⟨?_,?_⟩) v step
  · exact fun h => (other (same.symm.trans h)).elim
  exact fun n x y h => (edited prior call).1.2 n x y (same.symm.trans h)

theorem finish [Output α] (a : α) (ok : State b (Output.arena a)) : Builds b (.ok a) := by
  intro x get
  cases Result.ok_injective get
  exact ok

theorem failed [Output α] (e : Error) : Builds b (Result.fail e : Result α) := by
  simp [Builds,Returns]

end

scoped macro "name_fact" : tactic => `(tactic|
  first
  | assumption
  | (apply restore; assumption; first | assumption | exact ⟨nofun,nofun⟩)
  | (apply refill; assumption; rfl)
  | (refine State.weaken (by
      first
      | assumption
      | (apply restore; assumption; first | assumption | exact ⟨nofun,nofun⟩)
      | (apply refill; assumption; rfl)) ?_
     omega))

/-- The reserved body survives the expressions and rows stored after it. -/
scoped macro "name_held" : tactic => `(tactic|
  first
  | assumption
  | (refine Held.along (by assumption) ?_; assumption)
  | (refine Held.along (by assumption) (Held.along (by assumption) ?_); assumption)
  | (refine Held.along (by assumption) (Held.along (by assumption) (Held.along (by assumption)
      (Held.along (by assumption) (Held.along (by assumption) ?_)))); assumption))

scoped macro "name_step" : tactic => `(tactic|
  first
  | apply failed
  | (apply finish; name_fact)
  | (apply fill; name_held; name_fact; intro; intro; intro)
  | (apply modify; name_fact; intro; intro; intro; intro)
  | (apply naming; first
      | exact fun h _ _ run => interned h run
      | exact fun h _ _ run => part h run
      | exact fun h _ _ run => synthesized h run
      | exact fun h _ _ run => spelled h run
     name_fact; intro; intro; intro)
  | (apply skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair,Function.uncurry])

scoped macro "name_call" h:ident : tactic => `(tactic|
  first
  | (apply $h; name_fact)
  | (apply carry; apply $h; name_fact; port_arg; intro))

scoped macro "name_store" : tactic => `(tactic|
  (apply carry; apply declare; name_fact; (dsimp only; omega); port_arg; intro))

section

variable {b : Nat}

theorem addRows : ∀ g values, State b g → Builds b (graph.Graph.bundle g values) := by
  intro g values prior
  unfold graph.Graph.bundle
  repeat' name_step

theorem addExpression : ∀ g term site, State b g → Builds b (graph.Graph.expression g term site) := by
  intro g term site prior
  unfold graph.Graph.expression
  repeat' name_step

theorem addPatterns : ∀ g items, State b g → Builds b (graph.Graph.signature g items) := by
  intro g items prior
  unfold graph.Graph.signature
  repeat' name_step

theorem single : ∀ g value, State b g → Builds b (graph.Graph.single g value) := by
  intro g value prior
  unfold graph.Graph.single
  repeat' first | name_call addRows | name_step

end

end RustM4.Configured.SourceScheduledTables
