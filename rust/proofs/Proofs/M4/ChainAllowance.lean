import Proofs.M4.FullLookup
import Proofs.M4.DotRoutes
import Relations.M4.Completion

/-! Query a settled level at the exact allowance in the source
obligation. Bound scratch vectors by the distinct entries, so an
overestimate of lexical height never increases the caller's bill. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
  {f : Facts} {mode : scope.Chain} {w : KatLang.Ident} {spell : Spell}
  {i : graph.Instance} {rs : List Row}

private theorem unique_path {opt h} (rank : Ranked s h) (path : Chain s n w mode opt rs) :
    (rs.map fun r => r.id.val).Nodup ∧
    ∀ r ∈ rs, r.id.val < s.levels.val.length ∧ ∃ x ∈ opt, h r.id ≤ h x := by
  induction path with
  | endOf => simp
  | @cons r rs here _ ih =>
    have prior (q) (mem : q ∈ rs) : h q.id < h r.id := by
      obtain ⟨parent,edge,le⟩ := (ih.2 q mem).2
      exact le.trans_lt (rank.link _ _ here.read _ edge).2
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_⟩
    · intro seen
      obtain ⟨q,mem,eq⟩ := List.mem_map.mp seen
      have lt := prior q mem
      rw [show q.id = r.id from UScalar.eq_of_val_eq eq] at lt
      exact Nat.lt_irrefl _ lt
    intro q found
    rcases List.mem_cons.mp found with rfl | mem
    · exact ⟨(List.getElem?_eq_some_iff.mp here.read).choose,_,rfl,le_rfl⟩
    exact ⟨(ih.2 _ mem).1,_,rfl,(prior _ mem).le⟩

theorem chain_length {opt h} (rank : Ranked s h) (path : Chain s n w mode opt rs) :
    rs.length ≤ s.levels.val.length := by
  obtain ⟨unique,inside⟩ := unique_path rank path
  have within : (rs.map fun r => r.id.val) ⊆ List.range s.levels.val.length := by
    intro k hit
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    exact List.mem_range.mpr (inside r mem).1
  simpa using unique.length_le_of_subset within

theorem at_allowance (tables : TablesAt g s f) (opens : OpenTables g s f n)
    {h} (rank : Ranked s h) (room : s.levels.val.length < Usize.max)
    (inj : Function.Injective spell) (stored : i.val < s.levels.val.length)
    (mode : scope.Chain) (allowance : Usize) :
    ∃ rs c, Chain s n (spell n) mode (some i) rs ∧ Changes.new allowance = .ok c ∧
      (rs.length * scanBound f n ≤ allowance.val →
        ∀ r, (∃ d, queries.Facts.resolve f g s i n mode c = .ok (r,d)) ↔
          Answer g s f n (spell n) rs mode r) := by
  have index := tables.scopeTables
  obtain ⟨_,parents⟩ := stack mode spell rank i stored
  obtain ⟨rows,chain,_⟩ := construct index.binders index.promotions index.properties inj n parents
  let c : Changes := ⟨false,alloc.vec.Vec.new _,0#usize,allowance,alloc.vec.Vec.new _,0#usize⟩
  have fresh : Changes.new allowance = .ok c := rfl
  refine ⟨rows,c,chain,fresh,?_⟩
  intro funds
  have count := chain_length rank chain
  obtain ⟨r,d,run,ok⟩ := resolve (c := c) tables opens chain
    (by change 0 + 1 + rows.length ≤ Usize.max;omega)
    (by change 0 + rows.length ≤ Usize.max;omega)
    (by change 0 + _ ≤ allowance.val; simpa using funds)
  intro x
  constructor
  · rintro ⟨z,other⟩
    cases (Prod.mk.inj (Result.ok_injective (run.symm.trans other))).1
    exact ok
  intro answer
  rw [←ok.unique index.properties tables.offered answer]
  exact ⟨d,run⟩

end RustM4.Lookup
