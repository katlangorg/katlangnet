import Proofs.M4.SourceScheduledSettlementEntry

/-! Every plain read of a loaded program names a stored word. A read is
appended with a name that was interned directly before, or with the name
of the property whose value it unpacks. The bound on the word table is
carried through the document translation, the prelude and every import,
in the same way as for the names of stored members. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas.Std katlang_kernel RustM2 Access.Placement.Pass Access.Root
open SourceScheduledTables (Grown interned synthesized spelled part)
open SourceScheduledSettlement (Reads)

/-- A term reads only words below the bound. -/
private def Below (b : Nat) (t : graph.Term) : Prop := ∀ k, t = .Read k → k.val < b

/-- The bound protects a word that a later read still needs. -/
private def State (b : Nat) (g : graph.Graph) : Prop :=
  b ≤ g.names.words.val.length ∧ Words.Indexed g.names ∧ Reads g

private abbrev Builds (b : Nat) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => State b (Output.arena p)) call

section

variable {g : graph.Graph} {i : graph.Instance} {b c : Nat} {α β : Type}

private theorem State.weaken (h : State c g) (le : b ≤ c) : State b g := ⟨le.trans h.1,h.2⟩

private theorem State.names {m} (h : State b g) (grow : Grown g.names m) :
    State b {g with names := m} :=
  ⟨h.1.trans grow.size,grow.index,fun e hit k read => (h.2.2 e hit k read).trans_le grow.size⟩

private theorem State.key {m} {k : graph.Name} (h : State b g)
    (step : Grown g.names m ∧ k.val < m.words.val.length) :
    State (max b (k.val+1)) {g with names := m} := by
  refine ⟨?_,(h.names step.1).2⟩
  have := (h.names step.1).1
  have := step.2
  change b ≤ m.words.val.length at *
  change max b (k.val+1) ≤ m.words.val.length
  omega

private theorem slot {k} (prior : State b g) : Builds b (graph.Graph.slot g k) := by
  rintro ⟨_,_⟩ call
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact prior

private theorem edited {a back} (prior : State b g) (call : graph.Graph.edit g i = .ok (a,back)) :
    ∀ x : graph.Algorithm, State b (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact fun _ => prior

private theorem restore {back : graph.Algorithm → graph.Graph} {x : graph.Algorithm}
    (saved : ∀ x : graph.Algorithm, State b (back x)) : State b (back x) := saved x

private theorem declare {p} (prior : State b g) : Builds b (graph.Graph.declare g p) := by
  rintro ⟨_,_⟩ call
  unfold graph.Graph.declare at call
  obtain ⟨table,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  have added : State b {g with members := table} := prior
  exact edited added edit _

private theorem stored {t site} (prior : State b g) (low : Below b t) :
    Builds b (graph.Graph.expression g t site) := by
  rintro ⟨_,_⟩ call
  simp only [graph.Graph.expression] at call
  obtain ⟨table,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨prior.1,prior.2.1,?_⟩
  intro e hit k read
  change e ∈ table.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with old | rfl
  · exact prior.2.2 e old k read
  exact (low k read).trans_le prior.1

private theorem skip [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Builds b (k a)) : Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

private theorem carry [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Builds c m) (tail : ∀ a, State c (Output.arena a) → Builds b (k a)) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact tail a (first a call) v step

private theorem keep [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Builds b m) (tail : ∀ a, State b (Output.arena a) → Builds b (k a)) :
    Builds b (Aeneas.Std.bind m k) := carry first tail

private theorem naming [Output β] {m : Result (graph.Name × graph.Names)}
    {k : graph.Name × graph.Names → Result β}
    (call : Words.Indexed g.names → ∀ i u, m = .ok (i,u) →
      Grown g.names u ∧ i.val < u.words.val.length) (prior : State c g)
    (tail : ∀ i u, State (max c (i.val+1)) {g with names := u} → Builds b (k (i,u))) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨⟨i,u⟩,run,step⟩ := returned get
  exact tail i u (prior.key (call prior.2.1 i u run)) v step

private theorem growing [Output β] {m : Result (α × graph.Names)}
    {k : α × graph.Names → Result β}
    (call : Words.Indexed g.names → ∀ a u, m = .ok (a,u) → Grown g.names u) (prior : State c g)
    (tail : ∀ a u, State c {g with names := u} → Builds b (k (a,u))) :
    Builds b (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨⟨a,u⟩,run,step⟩ := returned get
  exact tail a u (prior.names (call prior.2.1 a u run)) v step

private theorem modify [Output β] {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (prior : State c g)
    (tail : ∀ (a : graph.Algorithm) (back : graph.Algorithm → graph.Graph),
      (∀ x : graph.Algorithm, State c (back x)) → Builds b (k (a,back))) :
    Builds b (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,back⟩,call,step⟩ := returned get
  exact tail a back (edited prior call) v step

private theorem finish [Output α] (a : α) (ok : State b (Output.arena a)) : Builds b (.ok a) := by
  intro x get
  cases Result.ok_injective get
  exact ok

private theorem failed [Output α] (e : Error) : Builds b (Result.fail e : Result α) := by
  simp [Builds,Returns]

end

local macro "read_fact" : tactic => `(tactic|
  first
  | assumption
  | (apply restore; assumption)
  | (refine State.weaken (by first | assumption | (apply restore; assumption)) ?_; omega))

local macro "read_step" : tactic => `(tactic|
  first
  | apply failed
  | (apply finish; read_fact)
  | (apply modify; read_fact; intro; intro; intro)
  | (apply naming; first
      | exact fun h _ _ run => interned h run
      | exact fun h _ _ run => part h run
      | exact fun h _ _ run => synthesized h run
      | exact fun h _ _ run => spelled h run
     read_fact; intro; intro; intro)
  | (apply skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair,Function.uncurry])

local macro "read_call" h:ident : tactic => `(tactic|
  first
  | (apply $h; read_fact)
  | (apply carry; apply $h; read_fact; port_arg; intro))

/-- A new expression that is no plain read, or a read of a word held here. -/
local macro "read_store" : tactic => `(tactic|
  first
  | (apply carry; apply stored; read_fact; (intro _ same; cases same; omega); port_arg; intro)
  | (apply carry; apply stored; read_fact; exact nofun; port_arg; intro)
  | (apply stored; read_fact; exact nofun))

section

variable {b : Nat}

private theorem addRows : ∀ g values, State b g → Builds b (graph.Graph.bundle g values) := by
  intro g values prior
  unfold graph.Graph.bundle
  repeat' read_step

private theorem addPatterns : ∀ g items, State b g → Builds b (graph.Graph.signature g items) := by
  intro g items prior
  unfold graph.Graph.signature
  repeat' read_step

private theorem single : ∀ g value, State b g → Builds b (graph.Graph.single g value) := by
  intro g value prior
  unfold graph.Graph.single
  repeat' first | read_call addRows | read_step

end

section

variable {n m : graph.Names} {r : lower.Region} {t : Slice U16} {d : raw.Document}

private theorem binding {b c} (h : Words.Indexed n)
    (run : lower.Region.binding r b t n = .ok (c,m)) : Grown n m := by
  unfold lower.Region.binding at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,spelling,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact (part h spelling).1

private theorem pattern {p q} (h : Words.Indexed n)
    (run : lower.Region.pattern r p t d n = .ok (q,m)) : Grown n m := by
  unfold lower.Region.pattern at run
  obtain ⟨⟨_,_,_,_⟩,step,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases p <;> dsimp only at step
  case Bind =>
    obtain ⟨⟨_,_⟩,bind,step⟩ := returned step
    cases Result.ok_injective step
    exact binding h bind
  case Hole =>
    obtain ⟨⟨_,_⟩,bind,step⟩ := returned step
    cases Result.ok_injective step
    exact (synthesized h bind).1
  case Text =>
    obtain ⟨⟨_,_⟩,bind,step⟩ := returned step
    cases Result.ok_injective step
    exact (part h bind).1
  case Boolean =>
    cases Result.ok_injective step
    exact .refl h
  all_goals
    obtain ⟨_,_,step⟩ := returned step
    cases Result.ok_injective step
    exact .refl h

private theorem expression {form e} (h : Words.Indexed n)
    (run : lower.Region.expression r form t d n = .ok (e,m)) :
    Grown n m ∧ Below m.words.val.length e := by
  unfold lower.Region.expression at run
  cases form <;> dsimp only at run
  case Resolve =>
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨(part h bind).1,fun k same => by cases same; exact (part h bind).2⟩
  case Text =>
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨(part h bind).1,nofun⟩
  case Load =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨(spelled h bind).1,fun k same => by cases same; exact (spelled h bind).2⟩
  case Dot =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨(part h bind).1,nofun⟩
  case Boolean | Empty | Placeholder =>
    cases Result.ok_injective run
    exact ⟨.refl h,nofun⟩
  case Number | Grace | Block | Capture | List | Unary =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨.refl h,nofun⟩
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨.refl h,nofun⟩

/-- Every stored expression reads a word below the bound. -/
private def All (b : Nat) (ns : alloc.vec.Vec graph.Expression) : Prop :=
  ∀ e ∈ ns.val, Below b e.term

private theorem expressions (t v v1 v2 v3 v4 v5 v6 v7 o k o1 o2 unit i i1 i2 i3 i4) : ∀ iter n ns,
    Words.Indexed n → All n.words.val.length ns →
      Returns (fun p => Grown n p.1 ∧ All p.1.words.val.length p.2)
        (lower.append_loop0 iter t v v1 v2 v3 v4 v5 v6 v7 o k o1 o2 n ns unit i i1 i2 i3 i4) := by
  apply lower.append_loop0.fixpoint_induct t v v1 v2 v3 v4 v5 v6 v7 o k o1 o2 unit i i1 i2 i3 i4
    (motive := fun loop => ∀ iter n ns, Words.Indexed n → All n.words.val.length ns →
      Returns (fun p => Grown n p.1 ∧ All p.1.words.val.length p.2) (loop iter n ns))
  · frame_admissible
  · intro loop ih iter n ns h all out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact ⟨.refl h,all⟩
    | some =>
      obtain ⟨⟨_,m⟩,term,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨table,push,run⟩ := returned run
      obtain ⟨step,low⟩ := expression h term
      have more : All m.words.val.length table := by
        intro e hit
        rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
        rcases hit with old | rfl
        · exact fun k same => (all e old k same).trans_le step.size
        exact low
      obtain ⟨grow,done⟩ := ih _ _ _ step.index more _ run
      exact ⟨step.trans grow,done⟩

end

section

variable {b : Nat}

private theorem bundles (r) : ∀ g items, State b g → Builds b (lower.Region.bundle r items g) := by
  intro g items prior
  unfold lower.Region.bundle
  repeat' read_step

private theorem rowLoop (u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop1 iter g u i i1 i2 i3 i4) := by
  apply lower.append_loop1.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_call bundles | read_step

private theorem chains (r) : ∀ g items, State b g → Builds b (lower.Region.links r items g) := by
  intro g items prior
  unfold lower.Region.links
  repeat' read_step

private theorem linkLoop (u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop2 iter g u i i1 i2 i3 i4) := by
  apply lower.append_loop2.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_call chains | read_step

private theorem patternLoop (r t d) : ∀ iter g ps,
    State b g → Builds b (lower.Region.pattern_list_loop iter r t d g ps) := by
  apply lower.Region.pattern_list_loop.fixpoint_induct r t d
    (motive := fun loop => ∀ iter g ps, State b g → Builds b (loop iter g ps))
  · frame_admissible
  · intro loop ih iter g ps prior
    dsimp only
    repeat' first
      | read_call ih
      | (apply growing; exact fun h _ _ run => pattern h run
         read_fact; intro _ _ _)
      | read_step

private theorem patternList (r t d) : ∀ g ps,
    State b g → Builds b (lower.Region.pattern_list r ps t d g) := by
  intro g ps prior
  unfold lower.Region.pattern_list
  repeat' first | read_call patternLoop | read_call addPatterns | read_step

private theorem allPatterns (t v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop3 iter t v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 g u i i1 i2
      i3 i4) := by
  apply lower.append_loop3.fixpoint_induct t v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_call patternList | read_step

private theorem bodySlots (u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop4 iter g u i i1 i2 i3 i4) := by
  apply lower.append_loop4.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_call slot | read_step

private theorem targetLoop (r t) : ∀ iter g ps,
    State b g → Builds b (lower.Region.unpack_loop iter r t g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r t
    (motive := fun loop => ∀ iter g ps, State b g → Builds b (loop iter g ps))
  · frame_admissible
  · intro loop ih iter g ps prior
    dsimp only
    repeat' first
      | read_call ih
      | (apply growing; exact fun h _ _ run => binding h run
         read_fact; intro _ _ _)
      | read_step

private theorem targets (r t) : ∀ g ps, State b g → Builds b (lower.Region.unpack r ps t g) := by
  intro g ps prior
  unfold lower.Region.unpack
  repeat' first | read_call targetLoop | read_call addPatterns | read_step

private theorem projections (r owner) (source : graph.Property) (t signature)
    (low : source.name.val < b) : ∀ iter g,
      State b g → Builds b (lower.Region.assignment_loop iter r owner source t g signature) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner source t signature
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first
      | read_call ih
      | read_call slot
      | read_store
      | read_call single
      | read_call declare
      | read_step

private theorem assignment (r owner) (source : graph.Property) (t) : ∀ g ps,
    State b g → source.name.val < b →
      Builds b (lower.Region.assignment r owner source ps t g) := by
  intro g ps prior low
  have loop := projections (b := b) r owner source t
  unfold lower.Region.assignment
  repeat' first
    | read_call targets
    | (apply loop; assumption; read_fact)
    | read_step

private theorem branchLoop (r) : ∀ iter g family,
    State b g → Builds b (lower.Region.family_loop iter r g family) := by
  intro iter g family
  revert iter g
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_step

private theorem family (r owner t) : ∀ g group,
    State b g → Builds b (lower.Region.family r owner group t g) := by
  intro g group prior
  unfold lower.Region.family
  repeat' first | read_call slot | read_call branchLoop | read_call declare | read_step

private theorem memberLoop (r owner t tree) : ∀ iter g,
    State b g → Builds b (lower.Region.members_loop iter r owner t tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner t tree
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first
      | read_call ih
      | (apply carry; apply assignment; read_fact; (dsimp only; omega); port_arg; intro)
      | read_call family
      | read_call declare
      | read_step

private theorem members (r owner t tree) : ∀ g scope,
    State b g → Builds b (lower.Region.members r owner scope t tree g) := by
  intro g scope prior
  unfold lower.Region.members
  repeat' first | read_call memberLoop | read_step

private theorem owners (t u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) : ∀ iter g,
    State b g → Builds b (lower.append_loop5 iter t g u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct t u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_call members | read_step

private theorem listed (unit t) (d : raw.Document) {g : graph.Graph} (prior : State b g) {iter n v i i1 i2 i3 i4}
    (run : lower.append_loop0 iter t d.tokens d.numbers d.tree.nodes d.tree.bundles d.tree.links
      d.tree.bodies d.tree.patterns d.tree.groups d.root d.diagnostics d.first_reserved d.height
      g.names g.nodes unit i i1 i2 i3 i4 = .ok (n,v)) :
    State b {g with names := n, nodes := v} := by
  have old : All g.names.words.val.length g.nodes := fun e hit k same => prior.2.2 e hit k same
  obtain ⟨grow,all⟩ := expressions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior.2.1 old _ run
  exact ⟨prior.1.trans grow.size,grow.index,all⟩

private theorem append (unit t d) : ∀ g, State b g → Builds b (lower.append unit t d g) := by
  intro g prior out run
  unfold lower.append at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,first,run⟩ := returned run
  have ready := listed _ _ _ prior first
  refine (?_ : Builds b _) _ run
  repeat' first
    | read_call rowLoop
    | read_call linkLoop
    | read_call allPatterns
    | read_call bodySlots
    | read_call owners
    | read_step

/-! The native names. No expression is stored here. -/

private theorem signature (k x y z) : ∀ g, State b g → Builds b (prelude.signature g k x y z) := by
  intro g prior
  unfold prelude.signature
  repeat' first
    | read_call slot
    | read_call addPatterns
    | (apply keep; rotate_left; port_arg; intro)
    | read_step

private theorem register (owner s k x y z) : ∀ g,
    State b g → Builds b (prelude.register g owner s k x y z) := by
  intro g prior
  unfold prelude.register prelude.member
  repeat' first | read_call signature | read_call declare | read_step

private theorem builtins (owner) : ∀ g, State b g → Builds b (prelude.builtins g owner) := by
  intro g prior
  unfold prelude.builtins
  repeat' first | read_call register | read_step

private theorem function (owner m s a x y) : ∀ g,
    State b g → Builds b (prelude.math g owner m s a x y) := by
  intro g prior
  unfold prelude.math prelude.member
  repeat' first | read_call signature | read_call declare | read_step

private theorem mathematics (owner m) : ∀ g,
    State b g → Builds b (prelude.mathematics g owner m) := by
  intro g prior
  unfold prelude.mathematics
  repeat' first | read_call function | read_step

private theorem parameters : ∀ iter n ps, Words.Indexed n →
    Returns (fun p => Grown n p.1) (prelude.operation_loop iter n ps) := by
  apply prelude.operation_loop.fixpoint_induct
    (motive := fun loop => ∀ iter n ps, Words.Indexed n →
      Returns (fun p => Grown n p.1) (loop iter n ps))
  · frame_admissible
  · intro loop ih iter n ps h out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .refl h
    | some =>
      obtain ⟨⟨_,_⟩,spelling,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have step := (interned h spelling).1
      exact step.trans (ih _ _ _ step.index _ run)

private theorem operation (owner op) : ∀ g,
    State b g → Builds b (prelude.operation g owner op) := by
  intro g prior out run
  unfold prelude.operation at run
  obtain ⟨⟨n,m⟩,spelling,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,args,run⟩ := returned run
  have named := prior.names (interned prior.2.1 spelling).1
  have ready := named.names (parameters _ _ _ named.2.1 _ args)
  refine (?_ : Builds b _) _ run
  unfold prelude.member
  repeat' first | read_call slot | read_call addPatterns | read_call declare | read_step

private theorem operations (owner) : ∀ iter g,
    State b g → Builds b (prelude.install_loop iter g owner) := by
  apply prelude.install_loop.fixpoint_induct owner
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | read_call ih | read_call operation | read_step

private theorem install (ops) : ∀ g, State b g → Builds b (prelude.install g ops) := by
  rintro g prior ⟨_,_⟩ call
  unfold prelude.install at call
  obtain ⟨⟨owner,_⟩,first,call⟩ := returned call
  obtain ⟨_,standard,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,directive,call⟩ := returned call
  obtain ⟨⟨_,_⟩,space,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,math,call⟩ := returned call
  obtain ⟨⟨_,_⟩,exported,call⟩ := returned call
  obtain ⟨_,functions,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,extra,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,two,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,three,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,four,call⟩ := returned call
  cases Result.ok_injective call
  have s1 := slot prior _ first
  have s2 := builtins _ _ s1 _ standard
  have s3 := register _ _ _ _ _ _ _ s2 _ directive
  have s4 := slot s3 _ space
  have named := s4.names (spelled s4.2.1 math).1
  have s5 := declare named _ exported
  have s6 := mathematics _ _ _ s5 _ functions
  have s7 := operations _ _ _ s6 _ extra
  have w1 := (spelled s7.2.1 one).1
  have w2 := (spelled w1.index two).1
  have w3 := (spelled w2.index three).1
  have w4 := (spelled w3.index four).1
  exact s7.names (w1.trans (w2.trans (w3.trans w4)))

/-! Imports. A splice redirects one member and stores no expression. -/

private theorem aliases (target) : ∀ iter n targets, Words.Indexed n →
    Returns (fun p => Grown n p.1)
      (modules.acquire.Loader.new_loop0_loop0 iter n targets target) := by
  apply modules.acquire.Loader.new_loop0_loop0.fixpoint_induct target
    (motive := fun loop => ∀ iter n targets, Words.Indexed n →
      Returns (fun p => Grown n p.1) (loop iter n targets))
  · frame_admissible
  · intro loop ih iter n targets h out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .refl h
    | some =>
      obtain ⟨⟨_,_⟩,spelling,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      have step := (interned h spelling).1
      exact step.trans (ih _ _ _ step.index _ run)

private theorem resources : ∀ iter g targets active cached, State b g →
    Builds b (modules.acquire.Loader.new_loop0 iter g targets active cached) := by
  apply modules.acquire.Loader.new_loop0.fixpoint_induct
    (motive := fun loop => ∀ iter g targets active cached, State b g →
      Builds b (loop iter g targets active cached))
  · frame_admissible
  · intro loop ih iter g targets active cached prior out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact prior
    | some p =>
      obtain ⟨_,_⟩ := p
      obtain ⟨⟨_,_⟩,canonical,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,others,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have one := (interned prior.2.1 canonical).1
      have two := aliases _ _ _ _ one.index _ others
      exact ih _ _ _ _ _ (prior.names (one.trans two)) _ run

private theorem start (settings inputs) : ∀ g,
    State b g → Builds b (modules.acquire.Loader.new g settings inputs) := by
  intro g prior
  unfold modules.acquire.Loader.new
  repeat' first | read_call resources | read_step

private theorem splice {l arena request unit cached} (prior : State b arena) :
    Builds b (modules.acquire.cache.Loader.splice l arena request unit cached) := by
  rintro ⟨_,_⟩ run
  rw [modules.acquire.cache.Loader.splice] at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some s =>
    cases entry : s.root with
    | none => simp [entry] at run
    | some id =>
      simp only [entry] at run
      obtain ⟨⟨_,_,_⟩,replace,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      cases dest : request.literal.holder with
      | some m =>
        rw [dest] at replace
        obtain ⟨⟨_,_⟩,_,replace⟩ := returned replace
        obtain ⟨⟨_,_⟩,_,replace⟩ := returned replace
        obtain ⟨_,_,replace⟩ := returned replace
        cases Result.ok_injective replace
        exact prior
      | none =>
        have changeAt : core.slice.Slice.get_mut
            (core.slice.index.SliceIndexUsizeSlice graph.Expression) arena.nodes.slice
              request.literal.node = .ok (arena.nodes.val[request.literal.node.val]?,
                arena.nodes.slice.set_opt request.literal.node) := RustM3.update _ _
        cases seen : arena.nodes.val[request.literal.node.val]? with
        | none =>
          simp [dest,lift,alloc.vec.Vec.deref_mut,changeAt,seen,RustM3.Slots.untouched] at replace
          obtain ⟨rfl,rfl,rfl⟩ := replace
          exact prior
        | some e =>
          simp [dest,lift,alloc.vec.Vec.deref_mut,changeAt,seen] at replace
          obtain ⟨rfl,rfl,rfl⟩ := replace
          refine ⟨prior.1,prior.2.1,?_⟩
          intro x hit
          change x ∈ (RustM3.write arena.nodes request.literal.node
            {e with term := .Block id}).val at hit
          rw [RustM3.write_val] at hit
          rcases List.mem_or_eq_of_mem_set hit with old | rfl
          · exact prior.2.2 x old
          exact nofun

private theorem defer : ∀ l g clause load c,
    State b g → Builds b (modules.acquire.Loader.defer l g clause load c) := by
  intro l g clause load c prior
  unfold modules.acquire.Loader.defer
  repeat' read_step

private theorem request : ∀ l g notices load c,
    State b g → Builds b (modules.acquire.Loader.spelling l g notices load c) := by
  intro l g notices load c prior
  unfold modules.acquire.Loader.spelling
  repeat' first
    | read_call defer
    | (apply keep; rotate_left; port_arg; intro)
    | read_step

private theorem parsed : ∀ l g notices r unit room,
    State b g → Builds b (modules.acquire.Loader.parsed l g notices r unit room) := by
  intro l g notices r unit room prior
  unfold modules.acquire.Loader.parsed
  repeat' first
    | read_call append
    | (apply keep; rotate_left; port_arg; intro)
    | read_step

private theorem accepted : ∀ l g notices r room t,
    State b g → Builds b (modules.acquire.Loader.accept l g notices r room t) := by
  intro l g notices r room t prior
  unfold modules.acquire.Loader.accept
  repeat' first | read_call parsed | read_step

private theorem fetched : ∀ l g notices inputs r,
    State b g → Builds b (modules.acquire.Loader.fetch l g notices inputs r) := by
  intro l g notices inputs r prior
  unfold modules.acquire.Loader.fetch
  repeat' first | read_call accepted | read_step

private theorem cached : ∀ l g notices r unit,
    State b g → Builds b (modules.acquire.cache.Loader.hit l g notices r unit) := by
  intro l g notices r unit prior
  unfold modules.acquire.cache.Loader.hit
  repeat' first | read_call splice | read_step

private theorem visit : ∀ l g notices inputs c load,
    State b g → Builds b (modules.acquire.Loader.visit l g notices inputs c load) := by
  intro l g notices inputs c load prior
  unfold modules.acquire.Loader.visit
  repeat' first
    | read_call request
    | read_call fetched
    | read_call cached
    | read_step

private theorem completed : ∀ l g notices r unit before,
    State b g → Builds b (modules.acquire.cache.Loader.finish l g notices r unit before) := by
  intro l g notices r unit before prior
  unfold modules.acquire.cache.Loader.finish
  repeat' first | read_call splice | read_step

private theorem step : ∀ l g notices inputs task,
    State b g → Builds b (modules.acquire.Loader.step l g notices inputs task) := by
  intro l g notices inputs task prior
  unfold modules.acquire.Loader.step
  repeat' first | read_call visit | read_call completed | read_step

private theorem executeLoop (inputs) : ∀ l g notices,
    State b g → Builds b (modules.acquire.Loader.execute_loop l g notices inputs) := by
  apply modules.acquire.Loader.execute_loop.fixpoint_induct inputs
    (motive := fun loop => ∀ l g notices, State b g → Builds b (loop l g notices))
  · frame_admissible
  · intro loop ih l g notices prior
    dsimp only
    repeat' first | read_call ih | read_call step | read_step

private theorem execute : ∀ l g notices inputs,
    State b g → Builds b (modules.acquire.Loader.execute l g notices inputs) := by
  intro l g notices inputs prior
  unfold modules.acquire.Loader.execute
  repeat' first | read_call executeLoop | read_step

private theorem load : ∀ g root native settings inputs notices,
    State b g → Builds b (modules.acquire.load g root native settings inputs notices) := by
  intro g root native settings inputs notices prior
  unfold modules.acquire.load
  repeat' first | read_call start | read_call execute | read_step

end

/-- Every plain read of an acquired program names a stored word. -/
theorem acquired_reads {text d profile ops policy inputs l}
    (run : katlang_kernel.acquire text d profile ops policy inputs = .ok l) : Reads l.program := by
  unfold katlang_kernel.acquire at run
  obtain ⟨g,fresh,run⟩ := returned run
  obtain ⟨⟨_,_⟩,translated,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,native,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,imports,run⟩ := returned run
  obtain ⟨⟨_,_⟩,recovery,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  have initial : State 0 g := by
    obtain ⟨_,same,index,_⟩ := Lowering.start
    cases Result.ok_injective (same.symm.trans fresh)
    refine ⟨Nat.zero_le _,index,?_⟩
    intro e hit
    rw [List.length_eq_zero_iff.mp (ParserRoom.offsets fresh).nodes] at hit
    cases hit
  have source := append _ _ _ _ initial _ translated
  have joined := load _ _ _ _ _ _ (install _ _ source _ native) _ imports
  exact (slot joined _ recovery).2.2

/-- Every plain read of an admitted program names a stored word. -/
theorem input_reads {l : Loaded} (input : Schedule.Input l) : Reads l.program := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := input
  exact acquired_reads run

end RustM4.Configured.SourceReachedSettlement
