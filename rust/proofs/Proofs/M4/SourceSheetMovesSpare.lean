import Proofs.M4.SourceSheetMovesCarries

/-! Resolution projection at unused addresses. An agreement step
can edit routing and endpoint information without changing this
projection. The only overwrite is in the read loop. -/

namespace RustM4.Sheet.SourceSheetMoves.Offsite

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Configured.SourceScheduledRewriting (edited_at)
open Configured.SourceAnswering (at_read)
open Configured.SourceSettling (Placed)
open Ownership.Settlement

variable {P : graph.Node → Prop} {g : graph.Graph} {s : scope.Scopes} {f x t : «structure».Facts}
  {α β γ : Type} {n : graph.Node} {c d : Changes} {i : graph.Instance}

def Spare (P : graph.Node → Prop) (f : «structure».Facts) :=
  ∀ n, P n → (f.references.val[n.val]?).map (·.resolution) = some .Unused

def Away (P : graph.Node → Prop) (s : scope.Scopes) :=
  ∀ n, P n → ¬Placed s n

theorem placed {s u : scope.Scopes} (steps : Tracks u s) (h : Placed u n) : Placed s n := by
  obtain ⟨l,inList,mem⟩ := h
  have here := List.mem_map_of_mem (f := position) inList
  rw [steps.levels] at here
  obtain ⟨r,inList,eq⟩ := List.mem_map.mp here
  have same := congrArg scope.Level.occurrences eq
  change r.occurrences = l.occurrences at same
  exact ⟨r,inList,by rwa [same]⟩

theorem Away.next {u : scope.Scopes} (h : Away P s) (steps : Tracks u s) : Away P u :=
  fun n hn hit => h n hn (placed steps hit)

theorem Spare.write {r back} (h : Spare P f) (run : Facts.at f n = .ok (r,back)) (v : Reference)
    (same : P n → v.resolution = r.resolution) : Spare P (back v) := by
  obtain ⟨read,rfl⟩ := at_read run
  intro j hj
  change ((RustM3.write f.references n v).val[j.val]?).map (·.resolution) = _
  rw [RustM3.write_val]
  by_cases eq : n.val = j.val
  · cases UScalar.eq_of_val_eq eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,Option.map_some,same hj]
    simpa [read] using h _ hj
  rw [List.getElem?_set_ne eq]
  exact h _ hj

private theorem Spare.refer {r back} (h : Spare P f) (run : Facts.at f n = .ok (r,back))
    (v : Reference) (same : v.resolution = r.resolution := by rfl) : Spare P (back v) :=
  h.write run v (fun _ => same)

private theorem marking (g : graph.Graph) (s : scope.Scopes) :
    ∀ steps x c o, Spare P x →
      Returns (fun p => Spare P p.2.1)
        (opens.Facts.target_loop steps x g s c o) := by
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ steps x c o, Spare P x →
      Returns (fun p => Spare P p.2.1) (loop steps x c o))
  · frame_admissible
  intro loop ih steps x c o h p run
  dsimp only at run
  obtain ⟨⟨top,steps1⟩,_,run⟩ := returned run
  cases top with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨r,back⟩,write,run⟩ := returned run
    exact ih _ _ _ _ (h.refer write _) _ run

theorem Spare.target {n : graph.Node} {o} (h : Spare P f)
    (run : opens.Facts.target f g s n c = .ok (o,x,d)) : Spare P x := by
  rw [opens.Facts.target] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨r,back⟩,write,run⟩ := returned run
  exact marking g s _ _ _ _ (h.refer write _) _ run

private theorem excluded {a g s i n c b u} (h : Spare P x)
    (run : agreement.Cover.exclude_open a g s x i n c = .ok (b,t,u)) : Spare P t := by
  rw [agreement.Cover.exclude_open] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  obtain ⟨absent,_,run⟩ := returned run
  by_cases found : core.option.Option.is_some absent = true
  · simp only [ite_eq_left found] at run
    cases Result.ok_injective run; exact h
  simp only [ite_eq_right found] at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some _ =>
    obtain ⟨empty,_,run⟩ := returned run
    cases empty with
    | false => cases Result.ok_injective run; exact h
    | true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      exact h

private theorem parent (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    ∀ o x c b, Spare P x →
      Returns (fun p => Spare P p.2.1) (agreement.Cover.rule_out_loop o a g s x n c b) := by
  apply agreement.Cover.rule_out_loop.fixpoint_induct a g s n
    (motive := fun loop => ∀ o x c b, Spare P x →
      Returns (fun p => Spare P p.2.1) (loop o x c b))
  · frame_admissible
  · intro loop ih o x c b h p run
    dsimp only at run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some i =>
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih _ _ _ _ (excluded h step) _ run

set_option maxHeartbeats 1300000 in
private theorem Spare.edge {a g s i n c b u} (h : Spare P x)
    (run : agreement.Cover.edge a g s x i n c = .ok (b,t,u)) : Spare P t := by
  rw [agreement.Cover.edge] at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,mark,run⟩ := returned run
  have indexed : Spare P y := by
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨⟨_,_⟩,write,mark⟩ := returned mark
    cases Result.ok_injective mark
    exact h.refer write _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact indexed
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact indexed.refer write _
  cases Result.ok_injective run
  exact indexed

set_option maxHeartbeats 1300000 in
private theorem applied (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (o : Bool) : ∀ x m b i, Spare P x →
    Returns (fun p => Spare P p.2.1) (agreement.Cover.apply_loop a g s x id m o b i) := by
  apply agreement.Cover.apply_loop.fixpoint_induct a g s id o
    (motive := fun loop => ∀ x m b i, Spare P x →
      Returns (fun p => Spare P p.2.1) (loop x m b i))
  · frame_admissible
  intro loop ih x m b i h p run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases n with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨e,_,run⟩ := returned run
    obtain ⟨⟨y,_,_,_⟩,named,run⟩ := returned run
    have first : Spare P y := by
      generalize e.term = term at named
      cases term <;> try (cases Result.ok_injective named; exact h)
      obtain ⟨⟨_,_⟩,_,named⟩ := returned named
      obtain ⟨⟨_,_,_⟩,step,named⟩ := returned named
      cases Result.ok_injective named
      split at step
      · obtain ⟨⟨_,_,_⟩,out,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        cases Result.ok_injective step
        exact parent _ _ _ _ _ _ _ _ h _ out
      cases Result.ok_injective step
      exact h
    obtain ⟨⟨w,_,_⟩,routed,run⟩ := returned run
    have second : Spare P w := by
      split at routed
      · obtain ⟨_,_,routed⟩ := returned routed
        split at routed
        · obtain ⟨_,_,routed⟩ := returned routed
          split at routed
          · obtain ⟨⟨_,_,_⟩,step,routed⟩ := returned routed
            obtain ⟨_,_,routed⟩ := returned routed
            cases Result.ok_injective routed
            exact first.edge step
          cases Result.ok_injective routed; exact first
        cases Result.ok_injective routed; exact first
      cases Result.ok_injective routed; exact first
    obtain ⟨⟨go,_⟩,_,run⟩ := returned run
    cases go with
    | true => exact ih _ _ _ _ second _ run
    | false => cases Result.ok_injective run; exact second

private theorem round (a : agreement.Cover) (g : graph.Graph) (o : Bool)
    (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it x m b, Spare P x →
    Returns (fun p => Spare P p.2.1)
      (agreement.observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m o a b) := by
  apply agreement.observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 o a
    (motive := fun loop => ∀ it x m b, Spare P x →
      Returns (fun p => Spare P p.2.1) (loop it x m b))
  · frame_admissible
  intro loop ih it x m b h p run
  dsimp only at run
  obtain ⟨⟨n,_⟩,_,run⟩ := returned run
  cases n with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨c,_,_⟩,step,run⟩ := returned run
    have next := applied a g _ n o x m false 0#usize h _ step
    cases c <;> exact ih _ _ _ _ next _ run

theorem Spare.observed (h : Spare P f) {g : graph.Graph} {s : scope.Scopes} {m u : budget.Meter} {o b : Bool}
    (run : agreement.observe g s f m o = .ok (b,t,u)) : Spare P t := by
  rw [agreement.observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · dsimp only at run
    split at run
    · cases Result.ok_injective run; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      exact round _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ run
    cases Result.ok_injective run; exact h
  cases Result.ok_injective run; exact h

end RustM4.Sheet.SourceSheetMoves.Offsite
