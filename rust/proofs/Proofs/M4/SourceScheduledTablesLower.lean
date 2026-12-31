import Proofs.M4.SlotCount
import Proofs.M4.SourceScheduledTablesNames

/-! Translate a whole document. Its expressions and patterns can intern
names, and its declarations read each member name before storing it. No
parser fact is needed for a translation that returned. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Access.Placement.Pass Access.Root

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
    (run : lower.Region.expression r form t d n = .ok (e,m)) : Grown n m := by
  unfold lower.Region.expression at run
  cases form <;> dsimp only at run
  case Text | Resolve =>
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    cases Result.ok_injective run
    exact (part h bind).1
  case Load =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    cases Result.ok_injective run
    exact (spelled h bind).1
  case Dot =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,bind,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact (part h bind).1
  case Boolean | Empty | Placeholder =>
    cases Result.ok_injective run
    exact .refl h
  case Number | Grace | Block | Capture | List | Unary =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact .refl h
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact .refl h

private theorem expressions (t v v1 v2 v3 v4 v5 v6 v7 o k o1 o2 unit i i1 i2 i3 i4) : ∀ iter n ns,
    Words.Indexed n → Returns (fun p => Grown n p.1)
      (lower.append_loop0 iter t v v1 v2 v3 v4 v5 v6 v7 o k o1 o2 n ns unit i i1 i2 i3 i4) := by
  apply lower.append_loop0.fixpoint_induct t v v1 v2 v3 v4 v5 v6 v7 o k o1 o2 unit i i1 i2 i3 i4
    (motive := fun loop => ∀ iter n ns, Words.Indexed n →
      Returns (fun p => Grown n p.1) (loop iter n ns))
  · frame_admissible
  · intro loop ih iter n ns h out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .refl h
    | some =>
      obtain ⟨⟨_,_⟩,term,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have step := expression h term
      exact step.trans (ih _ _ _ step.index _ run)

end

section

variable {b : Nat}

private theorem bundles (r) : ∀ g items, State b g → Builds b (lower.Region.bundle r items g) := by
  intro g items prior
  unfold lower.Region.bundle
  repeat' name_step

private theorem rowLoop (u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop1 iter g u i i1 i2 i3 i4) := by
  apply lower.append_loop1.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | name_call ih | name_call bundles | name_step

private theorem chains (r) : ∀ g items, State b g → Builds b (lower.Region.links r items g) := by
  intro g items prior
  unfold lower.Region.links
  repeat' name_step

private theorem linkLoop (u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop2 iter g u i i1 i2 i3 i4) := by
  apply lower.append_loop2.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | name_call ih | name_call chains | name_step

private theorem patternLoop (r t d) : ∀ iter g ps,
    State b g → Builds b (lower.Region.pattern_list_loop iter r t d g ps) := by
  apply lower.Region.pattern_list_loop.fixpoint_induct r t d
    (motive := fun loop => ∀ iter g ps, State b g → Builds b (loop iter g ps))
  · frame_admissible
  · intro loop ih iter g ps prior
    dsimp only
    repeat' first
      | name_call ih
      | (apply growing; exact fun h _ _ run => pattern h run
         name_fact; intro _ _ _)
      | name_step

private theorem patternList (r t d) : ∀ g ps,
    State b g → Builds b (lower.Region.pattern_list r ps t d g) := by
  intro g ps prior
  unfold lower.Region.pattern_list
  repeat' first | name_call patternLoop | name_call addPatterns | name_step

private theorem allPatterns (t v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop3 iter t v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 g u i i1 i2
      i3 i4) := by
  apply lower.append_loop3.fixpoint_induct t v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | name_call ih | name_call patternList | name_step

private theorem bodySlots (u i i1 i2 i3 i4) : ∀ iter g,
    State b g → Builds b (lower.append_loop4 iter g u i i1 i2 i3 i4) := by
  apply lower.append_loop4.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first
      | name_call ih
      | (apply reserve; exact nofun; exact nofun; name_fact; intro _ _ _ _)
      | name_step

private theorem targetLoop (r t) : ∀ iter g ps,
    State b g → Builds b (lower.Region.unpack_loop iter r t g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r t
    (motive := fun loop => ∀ iter g ps, State b g → Builds b (loop iter g ps))
  · frame_admissible
  · intro loop ih iter g ps prior
    dsimp only
    repeat' first
      | name_call ih
      | (apply growing; exact fun h _ _ run => binding h run
         name_fact; intro _ _ _)
      | name_step

private theorem targets (r t) : ∀ g ps, State b g → Builds b (lower.Region.unpack r ps t g) := by
  intro g ps prior
  unfold lower.Region.unpack
  repeat' first | name_call targetLoop | name_call addPatterns | name_step

private theorem projections (r owner source t signature) : ∀ iter g b,
    State b g → Builds b (lower.Region.assignment_loop iter r owner source t g signature) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner source t signature
    (motive := fun loop => ∀ iter g b, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g b prior
    dsimp only
    repeat' first
      | name_call ih
      | (apply reserve; exact nofun; exact nofun; name_fact; intro _ _ _ _)
      | (apply through; apply addExpression; name_fact
         exact fun _ _ run => Lowering.SlotCount.scalar run
         intro _ _ _ _)
      | (apply through; apply single; name_fact
         exact fun _ _ run => Lowering.SlotCount.single run
         intro _ _ _ _)
      | name_store
      | name_step

private theorem assignment (r owner source t) : ∀ g ps,
    State b g → Builds b (lower.Region.assignment r owner source ps t g) := by
  intro g ps prior
  unfold lower.Region.assignment
  repeat' first | name_call targets | name_call projections | name_step

private theorem branchLoop (r) : ∀ iter g family,
    State b g → Builds b (lower.Region.family_loop iter r g family) := by
  intro iter g family
  revert iter g
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | name_call ih | name_step

private theorem family (r owner t) : ∀ g group,
    State b g → Builds b (lower.Region.family r owner group t g) := by
  intro g group prior
  unfold lower.Region.family
  repeat' first
    | (apply carry; apply slot; exact nofun; name_fact; port_arg; intro)
    | name_call branchLoop
    | name_store
    | name_step

private theorem memberLoop (r owner t tree) : ∀ iter g,
    State b g → Builds b (lower.Region.members_loop iter r owner t tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner t tree
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first
      | name_call ih
      | name_call assignment
      | name_call family
      | name_store
      | name_step

private theorem members (r owner t tree) : ∀ g scope,
    State b g → Builds b (lower.Region.members r owner scope t tree g) := by
  intro g scope prior
  unfold lower.Region.members
  repeat' first | name_call memberLoop | name_step

private theorem owners (t u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) : ∀ iter g,
    State b g → Builds b (lower.append_loop5 iter t g u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct t u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | name_call ih | name_call members | name_step

theorem append (unit t d) : ∀ g, State b g → Builds b (lower.append unit t d g) := by
  intro g prior
  unfold lower.append
  repeat' first
    | (apply leading; exact fun h _ _ run => expressions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ run
       name_fact; intro _ _ _)
    | name_call rowLoop
    | name_call linkLoop
    | name_call allPatterns
    | name_call bodySlots
    | name_call owners
    | name_step

end

end RustM4.Configured.SourceScheduledTables
