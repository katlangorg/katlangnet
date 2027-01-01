import Proofs.M4.SourceScheduledRewritingLevels
import Proofs.M4.SourceReachedSettlementMarks

/-! The scope builder enters every body once and writes its rows once. So the
holders of all rows are distinct members of the program, and one table of
members bounds how often a detection turns to a holder. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas.Std katlang_kernel Ownership SourceAdmission.SourceBranches

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}

/-- What the builder has entered so far. -/
structure Housed (g : graph.Graph) (s : scope.Scopes) : Prop where
  owners : ∀ (n : Nat) r, s.sites.val[n]? = some (some r) → r.owner.val < s.levels.val.length
  once : s.order.val.Nodup
  taken : ∀ i ∈ s.order.val, ∃ l, s.levels.val[i.val]? = some l ∧ l.ingress ≠ none
  rows : ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l → Written g i l.written.val
  indexed : s.indexed.val.length = g.patterns.val.length
  signed : ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l →
    l.signature.val < g.patterns.val.length

private theorem advance {x ts u us} (old : Housed g s) (event : Event g p s ts x u us) :
    Housed g u := by
  cases event with
  | shared => exact old
  | present => exact old
  | last => exact old
  | child => exact old
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,w,cs,_,_,levels,rows,_⟩ := registered.placed
    have size : u.levels.val.length = s.levels.val.length := by rw [levels]; simp
    have fresh : e.body ∉ s.order.val := fun hit => by
      obtain ⟨k,read,full⟩ := old.taken _ hit
      cases Option.some.inj (read.symm.trans slot.level)
      exact full slot.unset
    have own : u.levels.val[e.body.val]? = some (layer l e a p v w s.earlier outer u.order) := by
      rw [levels,List.getElem?_set_ne fun h => slot.separate (UScalar.eq_of_val_eq h.symm),
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot.level).choose]
    have other : ∀ i : graph.Instance, i ≠ e.body → ∀ k, u.levels.val[i.val]? = some k →
        ∃ o, s.levels.val[i.val]? = some o ∧ k.written = o.written ∧ k.ingress = o.ingress ∧
          k.signature = o.signature := by
      intro i apart k read
      rw [levels] at read
      by_cases outside : (container s e).val = i.val
      · rw [← outside] at read ⊢
        rw [List.getElem?_set_self (by
          rw [List.length_set]
          exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)] at read
        cases Option.some.inj read
        exact ⟨outer,slot.ancestor,rfl,rfl,rfl⟩
      rw [List.getElem?_set_ne outside,
        List.getElem?_set_ne fun h => apart (UScalar.eq_of_val_eq h.symm)] at read
      exact ⟨k,read,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,?_,by rw [registered.signatures,List.length_set]; exact old.indexed,?_⟩
    · rw [registered.sites,size]; exact old.owners
    · rw [registered.order]
      exact List.nodup_append.mpr ⟨old.once,by simp,by
        intro i hit j one same
        cases List.mem_singleton.mp one
        exact fresh (same ▸ hit)⟩
    · intro i hit
      by_cases same : i = e.body
      · rw [same]
        exact ⟨_,own,by simp [layer]⟩
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨o,read,full⟩ := old.taken i hit
        have low : i.val < u.levels.val.length := size ▸ (List.getElem?_eq_some_iff.mp read).choose
        obtain ⟨_,again,_,eq,_⟩ := other i same _ (List.getElem?_eq_getElem low)
        cases Option.some.inj (read.symm.trans again)
        exact ⟨_,List.getElem?_eq_getElem low,by rw [eq]; exact full⟩
      exact (same (List.mem_singleton.mp hit)).elim
    · intro i hit k read
      by_cases same : i = e.body
      · subst same
        cases Option.some.inj (read.symm.trans own)
        exact rows
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨o,first,eq,_⟩ := other i same k read
        rw [eq]
        exact old.rows i hit o first
      exact (same (List.mem_singleton.mp hit)).elim
    intro i hit k read
    by_cases same : i = e.body
    · subst same
      cases Option.some.inj (read.symm.trans own)
      exact old.indexed ▸ slot.bound
    rw [registered.order] at hit
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨o,first,_,_,eq⟩ := other i same k read
      rw [eq]
      exact old.signed i hit o first
    exact (same (List.mem_singleton.mp hit)).elim
  | @occurrence n e l r _ next read free here bound record =>
    obtain ⟨v,added,levels⟩ := record.levels
    have size : u.levels.val.length = s.levels.val.length := by rw [levels]; simp
    have kept : ∀ (i : Nat) (k : scope.Level), u.levels.val[i]? = some k →
        ∃ o : scope.Level, s.levels.val[i]? = some o ∧ k.written = o.written ∧
          k.ingress = o.ingress ∧ k.signature = o.signature := by
      intro i k read
      rw [levels] at read
      by_cases same : r.owner.val = i
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).choose] at read
        cases Option.some.inj read
        exact ⟨l,here,rfl,rfl,rfl⟩
      rw [List.getElem?_set_ne same] at read
      exact ⟨k,read,rfl,rfl,rfl⟩
    refine ⟨?_,by rw [record.order]; exact old.once,?_,?_,by rw [record.index]; exact old.indexed,?_⟩
    · intro m r' at_
      rw [size]
      rw [record.sites] at at_
      by_cases same : n.val = m
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp free).choose] at at_
        cases Option.some.inj (Option.some.inj at_)
        exact (List.getElem?_eq_some_iff.mp here).choose
      rw [List.getElem?_set_ne same] at at_
      exact old.owners m r' at_
    · intro i hit
      rw [record.order] at hit
      obtain ⟨o,read,full⟩ := old.taken i hit
      have low : i.val < u.levels.val.length := size ▸ (List.getElem?_eq_some_iff.mp read).choose
      obtain ⟨_,again,_,eq,_⟩ := kept i.val _ (List.getElem?_eq_getElem low)
      cases Option.some.inj (read.symm.trans again)
      exact ⟨_,List.getElem?_eq_getElem low,by rw [eq]; exact full⟩
    · intro i hit k read
      rw [record.order] at hit
      obtain ⟨o,first,eq,_⟩ := kept i.val k read
      rw [eq]
      exact old.rows i hit o first
    intro i hit k read
    rw [record.order] at hit
    obtain ⟨o,first,_,_,eq⟩ := kept i.val k read
    rw [eq]
    exact old.signed i hit o first

private theorem trace {xs ts} (start : Housed g s) (path : Prefix g p s xs t ts) : Housed g t := by
  induction path with
  | refl => exact start
  | next _ event ih => exact advance ih event

private theorem begun {base math} (start : Initial s g p base math) : Housed g s := by
  refine ⟨fun n r read => ?_,by simp [start.order],by simp [start.order],by simp [start.order],
    start.flags,by simp [start.order]⟩
  rw [start.sites] at read
  cases List.eq_of_mem_replicate (List.mem_of_getElem? read)

private theorem unflagged {xs ys : List scope.Level}
    (same : List.Forall₂ (fun old now => now.written = old.written ∧ now.ingress = old.ingress ∧
      now.signature = old.signature) xs ys) : ys.length = xs.length ∧ ∀ (i : Nat) now,
        ys[i]? = some now → ∃ old, xs[i]? = some old ∧ now.written = old.written ∧
          now.ingress = old.ingress ∧ now.signature = old.signature := by
  induction same with
  | nil => simp
  | @cons old now _ _ head _ ih =>
    refine ⟨by simp [ih.1],fun i l read => ?_⟩
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨old,rfl,head⟩
    | succ i => exact ih.2 i l read

/-- The finished walk of the scope builder. -/
theorem housed {entry} (source : Completion.ScopeOrigins g p entry s) : Housed g s := by
  obtain ⟨base,math,first,last,_,start,_,_,_,history,_,_,same,_,sites,order,_,flags⟩ := source
  have done : Housed g last := by
    cases entry with
    | none =>
      change last = first at history
      rw [history]
      exact begun start
    | some i =>
      obtain ⟨a,_,path⟩ := history
      exact trace (begun start) path
  obtain ⟨size,older⟩ := unflagged (flags.imp fun _ _ eq => by rw [eq]; exact ⟨rfl,rfl,rfl⟩)
  refine ⟨by rw [sites,size]; exact done.owners,by rw [order]; exact done.once,?_,?_,
    by rw [same]; exact done.indexed,?_⟩
  · intro i hit
    rw [order] at hit
    obtain ⟨o,read,full⟩ := done.taken i hit
    have low : i.val < s.levels.val.length := size ▸ (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨_,again,_,eq,_⟩ := older i.val _ (List.getElem?_eq_getElem low)
    cases Option.some.inj (read.symm.trans again)
    exact ⟨_,List.getElem?_eq_getElem low,by rw [eq]; exact full⟩
  · intro i hit k read
    rw [order] at hit
    obtain ⟨o,first,eq,_⟩ := older i.val k read
    rw [eq]
    exact done.rows i hit o first
  intro i hit k read
  rw [order] at hit
  obtain ⟨o,first,_,_,eq⟩ := older i.val k read
  rw [eq]
  exact done.signed i hit o first

/-- Distinct places cost no more than the whole table. -/
theorem distinct_sum {α} (xs : List α) (cost : α → Nat) {is : List graph.Instance}
    (once : is.Nodup) (low : ∀ i ∈ is, i.val < xs.length) (own : graph.Instance → Nat)
    (each : ∀ i ∈ is, ∀ a, xs[i.val]? = some a → own i ≤ cost a) :
    (is.map own).sum ≤ (xs.map cost).sum := by
  let f : Nat → Nat := fun i => match xs[i]? with
    | some a => cost a
    | none => 0
  have whole : (List.range xs.length).map f = xs.map cost := by
    apply List.ext_getElem (by simp)
    intro i one two
    simp only [List.length_map,List.length_range] at one
    simp [f,List.getElem?_eq_getElem one]
  have pointwise : (is.map own).sum ≤ ((is.map (·.val)).map f).sum := by
    rw [List.map_map]
    refine List.sum_le_sum fun i hit => ?_
    have read := List.getElem?_eq_getElem (low i hit)
    simpa [f,read] using each i hit _ read
  have distinct : (is.map (·.val)).Nodup :=
    once.map fun i j same => UScalar.eq_of_val_eq same
  refine pointwise.trans ?_
  rw [← whole,← List.sum_toFinset f distinct,← List.sum_toFinset f List.nodup_range]
  apply Finset.sum_le_sum_of_subset
  intro i hit
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
  simpa using low j mem

end RustM4.Configured.SourceScheduledRewriting
