import Proofs.M4.SourceGainingPath
import Proofs.M4.ScopeMeasure
import Proofs.M4.ScopeCensus

/-! The index of the uses. Each level is indexed once, and each of its
expressions adds at most one entry. So the recorded expressions of all levels
bound the two lists. Every chain of entries goes down. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- A table whose values are positions below `n`. -/
structure Table (t : scope.Index Usize) (n : Nat) : Prop where
  aligned : Aligned t
  size : t.entries.val.length ≤ n
  low : ∀ i ∈ t.entries.val, i.val < n

theorem Table.weaken {t : scope.Index Usize} {n k : Nat} (h : Table t n) (le : n ≤ k) : Table t k :=
  ⟨h.aligned,h.size.trans le,fun i hit => (h.low i hit).trans_le le⟩

theorem Table.empty : ∃ t, scope.Index.new Usize = .ok t ∧ Table t 0 := by
  obtain ⟨t,run,good,nil,_⟩ := Ownership.empty Usize
  exact ⟨t,run,good,by simp [nil],by simp [nil]⟩

theorem Table.get {t : scope.Index Usize} {n : Nat} (h : Table t n) (i j : Usize) :
    ∃ o, scope.Index.get t i j = .ok o ∧ ∀ x, o = some x → x.val < n := by
  obtain ⟨o,run,found⟩ := indexed h.aligned i j
  refine ⟨o,run,fun x eq => ?_⟩
  obtain ⟨_,_,_,_,_,read⟩ := (found x).mp eq
  exact h.low x (List.mem_of_getElem? read)

/-- A new key takes the next entry. The write under a known key keeps the size. -/
private theorem replaces {α : Type} {t : scope.Index α} (h : Aligned t) (a b : Usize) (x : α)
    (room : t.entries.val.length < Usize.max) :
    ∃ u, scope.Index.replace t a b x = .ok u ∧ Aligned u ∧
      u.entries.val.length ≤ t.entries.val.length + 1 ∧
      ∀ y ∈ u.entries.val, y ∈ t.entries.val ∨ y = x := by
  obtain ⟨k,pack,_,_⟩ := Ownership.pair a b
  obtain ⟨i,fresh,keys,run,ok,read,law⟩ := RustM3.Names.intern h.keys k (by rwa [h.size])
  change ∃ u, Aeneas.Std.bind (scope.pair a b) _ = .ok u ∧ _
  rw [pack,bind_ok,run,bind_ok]
  cases fresh with
  | true =>
    obtain ⟨v,push,eq⟩ := RustM2.push t.entries x room
    refine ⟨⟨keys,v⟩,?_,⟨ok,by simp [law.2.2,eq,h.size]⟩,by simp [eq],by simp [eq]⟩
    change Aeneas.Std.bind (alloc.vec.Vec.push t.entries x) _ = _
    rw [push,bind_ok]
  | false =>
    obtain rfl : keys = t.keys := law
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [h.size] at low
    refine ⟨⟨t.keys,RustM3.write t.entries i x⟩,?_,
      ⟨h.keys,by simp [RustM3.write_val,h.size]⟩,by simp [RustM3.write_val],fun y hit => ?_⟩
    · change Aeneas.Std.bind (.ok _) _ = _
      rw [bind_ok]
      change Aeneas.Std.bind
        (core.slice.Slice.get_mut _ (alloc.vec.Vec.deref_mut t.entries).1 i) _ = _
      rw [RustM3.update,bind_ok,List.getElem?_eq_getElem low]
      rfl
    · dsimp only at hit
      rw [RustM3.write_val] at hit
      exact List.mem_or_eq_of_mem_set hit

/-- Entries under a table of their newest positions. Each holds what `Q`
says and names an entry below it. -/
structure Chained {α : Type} (Q : α → Prop) (t : scope.Index Usize)
    (v : alloc.vec.Vec (α × Option Usize)) : Prop where
  table : Table t v.val.length
  holds : ∀ e ∈ v.val, Q e.1
  down : ∀ (i : Nat) (e : α × Option Usize), v.val[i]? = some e → ∀ j, e.2 = some j → j.val < i

private theorem Chained.add {α : Type} {Q : α → Prop} {t : scope.Index Usize}
    {v : alloc.vec.Vec (α × Option Usize)} (h : Chained Q t v) (room : v.val.length < Usize.max)
    (a b : Usize) {x : α} (ok : Q x) : ∃ o, scope.Index.get t a b = .ok o ∧
      ∃ u, scope.Index.replace t a b (alloc.vec.Vec.len v) = .ok u ∧
      ∃ w, alloc.vec.Vec.push v (x,o) = .ok w ∧ Chained Q u w ∧
        w.val.length = v.val.length + 1 := by
  obtain ⟨o,get,low⟩ := h.table.get a b
  obtain ⟨u,put,good,few,old⟩ := replaces h.table.aligned a b (alloc.vec.Vec.len v)
    (h.table.size.trans_lt room)
  obtain ⟨w,push,eq⟩ := RustM2.push v (x,o) room
  have size : w.val.length = v.val.length + 1 := by rw [eq]; simp
  refine ⟨o,get,u,put,w,push,⟨⟨good,?_,fun i hit => ?_⟩,fun e hit => ?_,fun i e read j next => ?_⟩,size⟩
  · rw [size]
    exact few.trans (Nat.add_le_add_right h.table.size 1)
  · rw [size]
    rcases old i hit with hit | rfl
    · exact (h.table.low i hit).trans (Nat.lt_succ_self _)
    · simp
  · rw [eq] at hit
    rcases List.mem_append.mp hit with hit | hit
    · exact h.holds e hit
    · rw [List.mem_singleton.mp hit]
      exact ok
  · rw [eq,List.getElem?_append] at read
    split at read
    · exact h.down i e read j next
    · rename_i far
      have one := (List.getElem?_eq_some_iff.mp read).choose
      simp only [List.length_singleton] at one
      have at_ : i = v.val.length := by omega
      simp only [at_,Nat.sub_self,List.getElem?_cons_zero] at read
      cases Option.some.inj read
      rw [at_]
      exact low j next

/-- An edge of a use is a written path, or the use has none. -/
def Edged (g : graph.Graph) (o : Option graph.Node) : Prop :=
  ∀ n, o = some n → SourceScheduledResolution.Whole g n

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {i : graph.Instance}

/-- The two lists of uses with their tables. -/
structure Shelved (g : graph.Graph) (names providers : scope.Index Usize)
    (edges : alloc.vec.Vec (Option graph.Node × Option Usize))
    (targets : alloc.vec.Vec (graph.Node × Option Usize)) : Prop where
  edges : Chained (Edged g) names edges
  targets : Chained (Written g) providers targets

theorem first_use_runs {u : katlang_kernel.«structure».gain.Uses} {i : graph.Instance} {k : graph.Name}
    {o : Option Usize} (run : scope.Index.get u.by_name i k = .ok o) :
    katlang_kernel.«structure».gain.Uses.first_use u i k = .ok o := by
  unfold katlang_kernel.«structure».gain.Uses.first_use
  rw [run,bind_ok]
  cases o <;> rfl

theorem first_target_runs {u : katlang_kernel.«structure».gain.Uses} {i j : graph.Instance}
    {o : Option Usize} (run : scope.Index.get u.by_provider i j = .ok o) :
    katlang_kernel.«structure».gain.Uses.first_target u i j = .ok o := by
  unfold katlang_kernel.«structure».gain.Uses.first_target
  rw [run,bind_ok]
  cases o <;> rfl

private theorem promotes (f : «structure».Facts) (word : graph.Name) (o : Option graph.Node) :
    «structure».gain.can_promote f word o ⦃ _ => True ⦄ := by
  unfold «structure».gain.can_promote
  dsimp only
  split
  · exact returns rfl trivial
  · exact via _ (intrinsic_runs f word) fun _ _ => returns rfl trivial

theorem index_loop (v : Detector g p s f) (seen : scope.Index Unit) (m : budget.Meter)
    (i : graph.Instance) : ∀ (xs : List graph.Node) (it : Iter graph.Node) names edges providers targets,
      Rest it xs → (∀ n ∈ xs, Written g n) → Shelved g names providers edges targets →
      edges.val.length + xs.length ≤ Usize.max → targets.val.length + xs.length ≤ Usize.max →
      katlang_kernel.«structure».gain.Uses.index_loop it seen names edges providers targets m p s f i
        ⦃ z => Shelved g z.1 z.2.2.1 z.2.1 z.2.2.2 ∧ z.2.1.val.length ≤ edges.val.length + xs.length ∧
          z.2.2.2.val.length ≤ targets.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it names edges providers targets rest _ filed _ _
    rw [katlang_kernel.«structure».gain.Uses.index_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨filed,le_rfl,le_rfl⟩
  | cons n xs ih =>
    intro it names edges providers targets rest low filed roomE roomT
    obtain ⟨next,get,later⟩ := RustM2.more rest
    have here := low n List.mem_cons_self
    simp only [List.length_cons] at roomE roomT ⊢
    have on : ∀ names1 edges1 providers1 targets1, Shelved g names1 providers1 edges1 targets1 →
        edges1.val.length ≤ edges.val.length + 1 → targets1.val.length ≤ targets.val.length + 1 →
        katlang_kernel.«structure».gain.Uses.index_loop next seen names1 edges1 providers1 targets1 m p s f i
        ⦃ z => Shelved g z.1 z.2.2.1 z.2.1 z.2.2.2 ∧
          z.2.1.val.length ≤ edges.val.length + (xs.length + 1) ∧
          z.2.2.2.val.length ≤ targets.val.length + (xs.length + 1) ⦄ := by
      intro names1 edges1 providers1 targets1 ok fewE fewT
      obtain ⟨z,run,good,one,two⟩ := finishes (ih next names1 edges1 providers1 targets1 later
        (fun x hit => low x (List.mem_cons_of_mem _ hit)) ok (by omega) (by omega))
      exact returns run ⟨good,by omega,by omega⟩
    have stay := on names edges providers targets filed (Nat.le_succ _) (Nat.le_succ _)
    rw [katlang_kernel.«structure».gain.Uses.index_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (site_runs s n) (fun o1 _ => ?_)
    cases o1 with
    | none => exact stay
    | some site =>
      dsimp only
      have use : ∀ word : graph.Name, WP.spec (do
          let edge ← «structure».fallback p s n
          let b1 ← «structure».gain.can_promote f word edge
          if b1
          then
            let before ← katlang_kernel.«structure».gain.Uses.first_use
              { seen := seen, by_name := names, edges := edges, by_provider := providers,
                targets := targets, meter := m } i word
            let i4 := alloc.vec.Vec.len edges
            let i5 ← scope.Index.replace names i word i4
            let v2 ← alloc.vec.Vec.push edges (edge, before)
            katlang_kernel.«structure».gain.Uses.index_loop next seen i5 v2 providers targets m p s f i
          else katlang_kernel.«structure».gain.Uses.index_loop next seen names edges providers targets m p s f i)
          (fun z => Shelved g z.1 z.2.2.1 z.2.1 z.2.2.2 ∧
            z.2.1.val.length ≤ edges.val.length + (xs.length + 1) ∧
            z.2.2.2.val.length ≤ targets.val.length + (xs.length + 1)) := by
        intro word
        refine via _ (v.guard n) (fun edge whole => ?_)
        refine via _ (promotes f word edge) (fun b _ => ?_)
        split
        case isFalse => exact stay
        obtain ⟨o,first,u,put,w,push,good,more⟩ := filed.edges.add (by omega) i word (x := edge) whole
        rw [first_use_runs first,bind_ok]
        dsimp only
        rw [put,bind_ok,push,bind_ok]
        exact on u w providers targets ⟨good,filed.targets⟩ (by omega) (by omega)
      refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
      split
      · refine via _ (truly (reference_runs v.held here)) (fun r _ => ?_)
        cases r.open
        case Provider i1 =>
          dsimp only
          obtain ⟨o,first,u,put,w,push,good,more⟩ :=
            filed.targets.add (by omega) i i1 (x := n) here
          rw [first_target_runs first,bind_ok]
          rw [put,bind_ok,push,bind_ok]
          exact on names edges u w ⟨filed.edges,good⟩ (by omega) (by omega)
        all_goals
          dsimp only
          split
          · exact stay
          refine via _ (truly (v.expr here)) (fun e _ => ?_)
          cases e.term
          case Read word => exact use word
          all_goals exact stay
      · split
        · exact stay
        refine via _ (truly (v.expr here)) (fun e _ => ?_)
        cases e.term
        case Read word => exact use word
        all_goals exact stay

end RustM4.Configured.SourceGaining
