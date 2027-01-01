import Proofs.M4.SourceScheduledReadingsStarts

/-! The state of the clause reader. Its parts and the edges between them
are counted ahead: every unit of paid work brings at most two edges, and the
declarations and the open targets bring the others. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.clause (Clause Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : Clause} {P e r k : Nat} {i j : Usize} {id : graph.Instance} {n : graph.Node}

/-- The parts that have not changed yet. -/
def still (c : Clause) : Nat := c.changes.val.count false

/-- Room for `r` parts, for `k` unpaid edges on every list and for `e` paths. -/
structure Clear (g : graph.Graph) (P e r k : Nat) (c : Clause) : Prop where
  twin : c.readers.val.length = c.changes.val.length
  parts : c.changes.val.length + r ≤ Usize.max
  edges : ∀ l ∈ c.readers.val, l.val.length + 2 * left c.paths.clock + k ≤ Usize.max
  fresh : 2 * left c.paths.clock + k ≤ Usize.max
  pieces : Kept c.pieces g.bodies.val.length 1
  targets : Kept c.targets g.bodies.val.length 1
  lists : Kept c.lists g.bodies.val.length 1
  modules : Kept c.modules g.bodies.val.length 1
  inside : Kept c.inside g.bodies.val.length 1
  under : Kept c.under g.bodies.val.length 1
  provided : Aligned c.provided ∧ c.provided.entries.val.length + left c.paths.clock ≤ Usize.max
  seen : Aligned c.seen ∧ c.seen.entries.val.length + left c.paths.clock ≤ Usize.max
  work : ∃ n, Pile (fun _ : Part => True) Usize.max n c.work ∧ n + still c ≤ c.changes.val.length
  calm : Calm g P e c.paths
  limit : c.paths.limit.val = 0
  paid : left c.paths.clock ≤ 171798708224

/-- What the steps inside one expression keep. -/
structure Later (c d : Clause) : Prop where
  seen : d.seen = c.seen
  left : left d.paths.clock ≤ left c.paths.clock

theorem Later.refl (c : Clause) : Later c c := ⟨rfl,le_rfl⟩

theorem Later.trans {b : Clause} (h : Later b c) (l : Later c d) : Later b d :=
  ⟨l.seen.trans h.seen,l.left.trans h.left⟩

theorem Clear.weaken {r' k' : Nat} (h : Clear g P e r k c) (le : r' ≤ r) (le' : k' ≤ k) :
    Clear g P e r' k' c :=
  {h with
    parts := by have := h.parts; omega
    edges := fun l hit => by have := h.edges l hit; omega
    fresh := by have := h.fresh; omega}

/-- A paid step leaves room for two edges more. -/
theorem Clear.tick {m : budget.Meter} {u : Nat} (h : Clear g P e r k c)
    (le : left m + u ≤ left c.paths.clock) :
    Clear g P e r (k+2*u) {c with paths := {c.paths with clock := m}} :=
  {h with
    edges := fun l hit => by have := h.edges l hit; dsimp only; omega
    fresh := by have := h.fresh; dsimp only; omega
    provided := ⟨h.provided.1,by have := h.provided.2; dsimp only; omega⟩
    seen := ⟨h.seen.1,by have := h.seen.2; dsimp only; omega⟩
    calm := h.calm.clock m
    paid := by have := h.paid; dsimp only; omega}

theorem later_tick {m : budget.Meter} (le : left m ≤ left c.paths.clock) :
    Later c {c with paths := {c.paths with clock := m}} := ⟨rfl,le⟩

theorem edge_runs (h : Clear g P e r (k+1) c) (i j : Part) :
    Clause.edge c i j ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Part))
      c.readers.slice i = .ok (c.readers.val[i.val]?,c.readers.slice.set_opt i) := RustM3.update _ _
  rcases Nat.lt_or_ge i.val c.readers.val.length with low | high
  · have read := List.getElem?_eq_getElem low
    obtain ⟨w,push,all⟩ := RustM2.push c.readers.val[i.val] j
      (by have := h.edges _ (List.getElem_mem low); omega)
    refine returns (x := {c with readers := RustM3.write c.readers i w}) ?_ ⟨{h with
      twin := by dsimp only; rw [RustM3.write_val,List.length_set]; exact h.twin
      edges := fun l hit => ?_
      fresh := by have := h.fresh; dsimp only; omega
      work := h.work},⟨rfl,le_rfl⟩⟩
    · simp [Clause.edge,lift,alloc.vec.Vec.deref_mut,write,read,push]
      rfl
    · have hit : l ∈ c.readers.val.set i.val w := by rw [← RustM3.write_val]; exact hit
      dsimp only
      rcases List.mem_or_eq_of_mem_set hit with old | rfl
      · have := h.edges l old
        omega
      · have := h.edges _ (List.getElem_mem low)
        rw [all,List.length_append,List.length_singleton]
        omega
  · have same := RustM3.Slots.untouched c.readers i
    refine returns (x := c) ?_ ⟨h.weaken le_rfl (Nat.le_succ k),.refl c⟩
    simp [Clause.edge,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_none high]
    rw [same]

theorem between_runs (h : Clear g P e r (k+2) c) (q t : Piece) (through : Bool) :
    Clause.read c q t through ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  unfold Clause.read
  split
  all_goals
    go edge_runs (k := k+1) h _ _ as b ⟨one,on⟩
    obtain ⟨d,run,two,on'⟩ := finishes (edge_runs one _ _)
    exact returns run ⟨two,on.trans on'⟩

theorem part_runs (h : Clear g P e (r+1) k c) :
    Clause.part c ⦃ _ d => Clear g P e r k d ∧ Later c d ⦄ := by
  have room := h.parts
  have twin := h.twin
  obtain ⟨v,push,all⟩ := RustM2.push c.changes false (by omega)
  obtain ⟨w,push',all'⟩ := RustM2.push c.readers (alloc.vec.Vec.new Part) (by omega)
  unfold Clause.part
  rw [push,bind_ok,push',bind_ok]
  refine returns rfl ⟨{h with
    twin := by dsimp only; simp [all,all',twin]
    parts := by dsimp only; rw [all,List.length_append,List.length_singleton]; omega
    edges := fun l hit => ?_
    work := ?_},⟨rfl,le_rfl⟩⟩
  · have hit : l ∈ c.readers.val ++ [alloc.vec.Vec.new Part] := all' ▸ hit
    rcases List.mem_append.mp hit with old | new
    · exact h.edges l old
    · cases List.mem_singleton.mp new
      have := h.fresh
      simpa using this
  · obtain ⟨n,pile,le⟩ := h.work
    refine ⟨n,pile,?_⟩
    simp only [still] at le ⊢
    rw [all,List.length_append,List.length_singleton,List.count_append]
    simp only [List.count_singleton,BEq.rfl,↓reduceIte]
    omega

theorem piece_runs (h : Clear g P e (r+2) (k+1) c) :
    Clause.piece c ⦃ _ d => Clear g P e r k d ∧ Later c d ⦄ := by
  unfold Clause.piece
  go part_runs (r := r+1) h as ⟨i,b⟩ ⟨one,on⟩
  simp only [uncurry_apply_pair]
  go part_runs one as ⟨j,b1⟩ ⟨two,on1⟩
  simp only [uncurry_apply_pair]
  go edge_runs two i j as b2 ⟨three,on2⟩
  exact returns rfl ⟨three,(on.trans on1).trans on2⟩

end RustM4.Configured.SourceScheduledReadings
