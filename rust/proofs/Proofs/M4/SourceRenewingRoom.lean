import Proofs.M4.SourceReplayingRewrite
import Proofs.M4.PlannedKernel

/-! The room of a planned rewrite. Each occurrence pays at its end for the expressions and the rows
that it added, so the storage that a clean meter has left bounds the growth of the program. The
lists that the rewrite walks are short, and a new row is never much longer than the old ones. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceChoosing (Later)
open Patterns (Expansion Contents child Ready)

variable {b g h k z : graph.Graph} {m u : overlay.Map} {Q : Nat → overlay.Origin → Prop}
  {x y i r c L M : Nat} {ps : graph.Patterns} {s t : budget.Meter}

/-! ## The meter -/

/-- The storage that a meter can still charge. -/
def left (m : budget.Meter) : Nat := m.max_storage.val - m.storage.val

theorem left_later (a : Later s t) : left t ≤ left s := by
  have := a.storage
  unfold left
  rw [a.max_storage]
  omega

/-- A charge that succeeds takes its amount from the storage that is left. -/
theorem charge (m : budget.Meter) (n : Usize) : budget.Meter.allocate m n ⦃ b t => Later m t ∧
    (b = true → t.failure = none ∧ left t + n.val ≤ left m) ∧ (b = false → t.failure ≠ none) ⦄ := by
  obtain ⟨⟨b,t⟩,run,later,yes,no⟩ := finishes (SourceChoosing.allocate_runs m n)
  refine returns run ⟨later,fun good => ?_,no⟩
  obtain ⟨clean,sum,fit⟩ := yes good
  refine ⟨clean,?_⟩
  unfold left
  rw [later.max_storage]
  by_cases zero : n.val = 0
  · omega
  · have := fit zero
    omega

/-! ## Short lists -/

/-- The list `ps` is stored, and a walk through it meets at most 402653184 patterns. -/
def Tight (h : graph.Graph) (ps : graph.Patterns) : Prop :=
  ∃ v ys, h.patterns.val[ps.val]? = some v ∧ Expansion h v.val ys ∧ ys.length ≤ 402653184

/-- The list inside a pattern is stored and has a short walk. -/
def Snug (h : graph.Graph) (p : graph.Pattern) : Prop := ∀ id, child p = some id → Tight h id

theorem Tight.low (t : Tight h ps) : ps.val < h.patterns.val.length := by
  obtain ⟨_,_,read,_⟩ := t
  exact (List.getElem?_eq_some_iff.mp read).choose

/-- The walk through a list contains the walks through the lists inside it. -/
private theorem expansion_kid {xs ys} (e : Expansion g xs ys) : ∀ p ∈ ys, ∀ id, child p = some id →
    ∃ v zs, g.patterns.val[id.val]? = some v ∧ Expansion g v.val zs ∧ zs.length ≤ ys.length := by
  induction e with
  | empty => intro p hit; cases hit
  | @node p ps children below rest kid tree _ one two =>
    intro a hit id eq
    simp only [List.length_cons,List.length_append]
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold Contents at kid
      rw [eq] at kid
      obtain ⟨v,read,rfl⟩ := kid
      exact ⟨v,below,read,tree,by omega⟩
    · rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨v,zs,a1,a2,a3⟩ := one a hit id eq
        exact ⟨v,zs,a1,a2,by omega⟩
      · obtain ⟨v,zs,a1,a2,a3⟩ := two a hit id eq
        exact ⟨v,zs,a1,a2,by omega⟩

private theorem snug_all {xs ys} (e : Expansion h xs ys) (few : ys.length ≤ 402653184) :
    ∀ p ∈ ys, Snug h p := fun p hit id eq => by
  obtain ⟨v,zs,read,full,le⟩ := expansion_kid e p hit id eq
  exact ⟨v,zs,read,full,le.trans few⟩

/-- The program of a rewrite, with the lists and the names of `h`. -/
structure Views (h g : graph.Graph) : Prop where
  finite : ∀ v ∈ h.patterns.val, ∃ ys, Expansion h v.val ys
  named : ∀ v ∈ h.patterns.val, ∀ p ∈ v.val, ∀ a, p.kind = .Bind a →
    a.name.val < h.names.words.val.length
  patterns : g.patterns = h.patterns
  names : g.names = h.names

theorem Views.move (q : Views h g) (move : Moves m g u k) : Views h k :=
  ⟨q.finite,q.named,move.patterns.trans q.patterns,move.under.stable.names.trans q.names⟩

theorem Views.shift (q : Views h g) (move : Shifts m g u k) : Views h k :=
  ⟨q.finite,q.named,move.patterns.trans q.patterns,move.under.stable.names.trans q.names⟩

theorem Views.items (q : Views h g) (low : ps.val < h.patterns.val.length) :
    ∃ v, h.patterns.val[ps.val]? = some v ∧ v ∈ h.patterns.val ∧
      graph.Graph.items g ps = .ok (alloc.vec.Vec.deref v) := by
  have read := List.getElem?_eq_getElem low
  refine ⟨_,read,List.getElem_mem low,?_⟩
  unfold graph.Graph.items
  simp only [fetch,deref_val,q.patterns,read,bind_ok]

/-- A list with a short walk, read from the program of the rewrite. -/
theorem Views.open (q : Views h g) (t : Tight h ps) :
    ∃ v ys, h.patterns.val[ps.val]? = some v ∧ v ∈ h.patterns.val ∧
      graph.Graph.items g ps = .ok (alloc.vec.Vec.deref v) ∧ Expansion h v.val ys ∧
        ys.length ≤ 402653184 ∧ v.val.length ≤ 402653184 ∧ ∀ p ∈ v.val, Snug h p := by
  obtain ⟨v,ys,read,full,few⟩ := id t
  obtain ⟨w,again,mem,run⟩ := q.items t.low
  cases Option.some.inj (read.symm.trans again)
  exact ⟨v,ys,read,mem,run,full,few,(expansion_long full).trans few,
    fun p hit => snug_all full few p (expansion_mem full p hit)⟩

/-- A walk through one list. -/
theorem Views.walk (q : Views h g) (t : Tight h ps) :
    ∃ ys c, ys.length ≤ 402653184 ∧ walk.PatternWalk.start ps = .ok c ∧ Ready g c ys ∧
      ∀ p ∈ ys, Snug h p := by
  obtain ⟨v,ys,read,full,few⟩ := t
  obtain ⟨c,run,ready⟩ := Patterns.start (g := g) (by rw [q.patterns]; exact read)
    (expansion_same q.patterns full)
  exact ⟨ys,c,few,run,ready,snug_all full few⟩

/-! ## New rows -/

/-- Every row that is in `z` and not in `g` has at most `L` entries. -/
def Fresh (g z : graph.Graph) (L : Nat) : Prop := ∀ (j : Nat) v, g.rows.val.length ≤ j →
  z.rows.val[j]? = some v → v.val.length ≤ L

theorem Fresh.same (eq : z.rows = g.rows) : Fresh g z L := fun j v high read => by
  rw [eq,List.getElem?_eq_none high] at read
  cases read

private theorem Fresh.more (a : Fresh g z L) (le : L ≤ M) : Fresh g z M :=
  fun j v high read => (a j v high read).trans le

/-- Old and new rows together. -/
private theorem Fresh.all (a : Fresh g z M) (under : Under g z)
    (old : ∀ v ∈ g.rows.val, v.val.length ≤ M) :
    ∀ v ∈ z.rows.val, v.val.length ≤ M := by
  intro v hit
  obtain ⟨j,low,rfl⟩ := List.mem_iff_getElem.mp hit
  have read := List.getElem?_eq_getElem low
  by_cases early : j < g.rows.val.length
  · have here := List.getElem?_eq_getElem early
    rw [← Option.some.inj ((under.row here).symm.trans read)]
    exact old _ (List.getElem_mem early)
  · exact a j _ (by omega) read

/-- The expressions and the rows that are in `z` and not in `g`. -/
def added (g z : graph.Graph) : Nat :=
  (z.nodes.val.length - g.nodes.val.length) + (z.rows.val.length - g.rows.val.length)

theorem added_trans (one : Under g z) (two : Under z k) : added g k = added g z + added z k := by
  have := one.nodes.length_le
  have := one.rows.length_le
  have := two.nodes.length_le
  have := two.rows.length_le
  unfold added
  omega

/-- There are at most `T` rows, and each has at most `T` entries. -/
def Broad (g : graph.Graph) (T : Nat) : Prop :=
  g.rows.val.length ≤ T ∧ ∀ v ∈ g.rows.val, v.val.length ≤ T

/-- From `g` to `z` the rows grow by at most `n` more than the new expressions and rows. -/
def Swells (g z : graph.Graph) (n : Nat) : Prop := ∀ T, Broad g T →
  T + added g z + n ≤ 4294967295 → Broad z (T + added g z + n)

theorem Swells.more {n n' : Nat} (a : Swells g z n) (le : n ≤ n') : Swells g z n' := by
  intro T broad fit
  obtain ⟨one,two⟩ := a T broad (by omega)
  exact ⟨by omega,fun v hit => (two v hit).trans (by omega)⟩

theorem Swells.trans {n n' : Nat} (a : Swells g z n) (d : Swells z k n') (one : Under g z)
    (two : Under z k) : Swells g k (n+n') := by
  intro T broad fit
  have sum := added_trans one two
  obtain ⟨p,q⟩ := d _ (a T broad (by omega)) (by omega)
  exact ⟨by omega,fun v hit => (q v hit).trans (by omega)⟩

theorem Swells.same (eq : z.rows = g.rows) : Swells g z 0 := by
  rintro T ⟨one,two⟩ _
  rw [← eq] at one two
  exact ⟨by omega,fun v hit => (two v hit).trans (by omega)⟩

theorem Swells.fresh (a : Fresh g z (added g z)) (under : Under g z) : Swells g z 0 := by
  rintro T ⟨one,two⟩ _
  have := under.rows.length_le
  refine ⟨by unfold added; omega,(a.more (by omega)).all under fun v hit => ?_⟩
  exact (two v hit).trans (by omega)

/-- A step that adds at most `n` rows or entries to any short program. -/
theorem Swells.tight {n : Nat} (a : ∀ T, Broad g T → T + n ≤ 4294967295 → Broad z (T + n)) :
    Swells g z n := by
  intro T broad fit
  obtain ⟨one,two⟩ := a T broad (by omega)
  exact ⟨by omega,fun v hit => (two v hit).trans (by omega)⟩

/-- A state with other room. -/
theorem refill (p : State Q b x y m g i r c) {x' y' i' r' : Nat}
    (small : x' ≤ Usize.max ∧ y' ≤ Usize.max)
    (nodes : g.nodes.val.length + i' ≤ x') (rows : g.rows.val.length + r' ≤ y')
    (wide : ∀ v ∈ g.rows.val, v.val.length + r' ≤ y') : State Q b x' y' m g i' r' c :=
  ⟨p.under,p.inside,p.placed,⟨nodes,rows,p.left.links,small,wide⟩,p.sinks⟩

/-- A state with room for exactly `n` more entries in each row. -/
theorem squeeze (p : State Q b x y m g i r c) {n : Nat} (broad : Broad g L) (fit : L + n ≤ 4294967295) :
    State Q b x (L+n) m g i n c :=
  refill p ⟨p.left.small.1,fit.trans RustM3.Driver.platform⟩ p.left.nodes (by have := broad.1; omega)
    fun v hit => by have := broad.2 v hit; omega

theorem broad_left (p : State Q b x y m g i r c) : Broad g y :=
  ⟨by have := p.left.rows; omega,fun v hit => by have := p.left.wide v hit; omega⟩

end RustM4.Configured.SourceRenewing
