import Relations.M4.CoreBridge

/-! Address controls for braced clauses. This isolates the raw storage
invariant. The parser and lowering test runs both shapes from source. -/
namespace RustM4.CoreView.Wrapper

open Aeneas.Std katlang_kernel Lowering

private theorem room : 65536 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

private def one {α : Type} (x : α) : alloc.vec.Vec α :=
  .from [x] (by have := room; simp; omega)

private def variableUse : raw.Expr :=
  ⟨.Resolve ⟨9#usize,10#usize⟩,some ⟨9#usize,10#usize⟩,none,0#usize⟩

private def wrapper : raw.Expr :=
  ⟨.Block 1#usize,some ⟨7#usize,12#usize⟩,none,0#usize⟩

private def branch : raw.Clause :=
  ⟨⟨0#usize,1#usize⟩,⟨0#usize,4#usize⟩,⟨0#usize,12#usize⟩,0#usize,1#usize,false,none,false⟩

/- Storage shape of `F(x) = { x }`. Bundle 2 contains the wrapper
from the right hand side. Changing only the root output address to 2
makes that same wrapper a second use of the written clause's body. -/
private def discarded : raw.Scope := ⟨0#usize,.new _,2#usize,false⟩

private def copies : Nat → Nat
  | 0 => 0
  | 1 => 1
  | Nat.succ (Nat.succ _) => 2

def sample (out : raw.Bundle) (layers : Nat) : raw.Tree :=
  { nodes := .from [variableUse,wrapper] (by have := room; simp; omega)
    bundles := .from [.new _,.new _,one 1#usize,one 0#usize,.new _]
      (by have := room; simp; omega)
    links := .new _
    bodies := .from ([⟨1#usize,one (.Clauses 0#usize),out,false⟩,
      ⟨4#usize,.new _,3#usize,true⟩] ++ List.replicate (copies layers) discarded)
      (by
        have h : copies layers ≤ 2 := by
          cases layers with
          | zero => decide
          | succ n => cases n <;> simp [copies]
        have := room
        simp
        omega)
    patterns := one (one (.Bind ⟨⟨2#usize,3#usize⟩,.Fixed⟩))
    groups := one ⟨one branch,.Ordinary,none,false⟩ }

private theorem shared (r : lower.Region) (output : raw.Bundle) (layers : Nat) :
    ¬ FreeNode r (sample output layers) 1#usize := by
  intro valid
  have blocked := valid wrapper rfl
  cases layers with
  | zero => exact blocked List.mem_cons_self
  | succ n => cases n <;> exact blocked List.mem_cons_self

theorem detached (r : lower.Region) (layers : Nat) :
    SeparateUses r (sample 0#usize layers) (some 0#usize) := by
  have no_rows {b : raw.Bundle} (empty : (sample 0#usize layers).bundles.val[b.val]? = some (.new _)) :
      FreeRows r (sample 0#usize layers) b := by
    intro v read
    cases Option.some.inj (read.symm.trans empty)
    exact fun _ mem => nomatch mem
  have first : FreeRows r (sample 0#usize layers) 3#usize := by
    intro v read n mem e lookup
    have eq : v = one 0#usize := Option.some.inj (read.symm.trans rfl)
    rw [eq] at mem
    obtain rfl : n = 0#usize := List.mem_singleton.mp mem
    have x : e = variableUse := Option.some.inj (lookup.symm.trans rfl)
    rw [x]
    trivial
  have contents : FreeBody r (sample 0#usize layers) 1#usize := by
    intro s get
    have eq : s = ⟨4#usize,.new _,3#usize,true⟩ := Option.some.inj (get.symm.trans rfl)
    rw [eq]
    exact ⟨no_rows rfl,first⟩
  constructor
  · intro e mem
    change e ∈ [variableUse,wrapper] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · trivial
    · exact contents
  · exact fun _ mem => nomatch mem
  · rintro i eq
    cases eq
    intro s get
    have same : s = ⟨1#usize,one (.Clauses 0#usize),0#usize,false⟩ :=
      Option.some.inj (get.symm.trans rfl)
    rw [same]
    exact ⟨no_rows rfl,no_rows rfl⟩
  · intro group mem c h
    obtain rfl : group = ⟨one branch,.Ordinary,none,false⟩ := List.mem_singleton.mp mem
    obtain rfl : c = branch := List.mem_singleton.mp h
    exact contents
  · intro s mem p atScope
    simp only [sample,alloc.vec.Vec.from_val] at mem
    rcases List.mem_append.mp mem with stored|ignored
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at stored
      rcases stored with rfl|rfl
      · obtain rfl : p = .Clauses 0#usize := List.mem_singleton.mp atScope
        trivial
      · exact nomatch atScope
    · obtain rfl := (List.mem_replicate.mp ignored).2
      exact nomatch atScope

/-- Neither the first discarded scope nor any later one can be checked
as if it were the program root. -/
theorem parenthesized (r : lower.Region) (layers : Nat) :
    SeparateUses r (sample 0#usize (layers+1)) (some 0#usize) ∧
    ¬ FreeBody r (sample 0#usize (layers+1)) 2#usize := by
  refine ⟨detached r _,fun used => ?_⟩
  have found : (sample 0#usize (layers+1)).bodies.val[(2#usize).val]? = some discarded := by
    cases layers <;> rfl
  exact shared r _ _ ((used _ found).2 (one 1#usize) rfl _ List.mem_cons_self)

theorem reused (r : lower.Region) (layers : Nat) :
    ¬ SeparateUses r (sample 2#usize layers) (some 0#usize) := by
  intro uses
  have root := uses.rows _ rfl ⟨1#usize,one (.Clauses 0#usize),2#usize,false⟩ rfl
  exact shared r _ _ (root.2 (one 1#usize) rfl _ List.mem_cons_self)

end RustM4.CoreView.Wrapper
