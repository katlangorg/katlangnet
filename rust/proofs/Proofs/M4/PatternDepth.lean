import Relations.M4.Patterns

/-! A finite pattern expansion can repeat a shared sublist arbitrarily
often. On one live path every child expands to strictly fewer entries
than its parent, so the stack fits in the number of stored lists. -/

namespace RustM4.Patterns

open Aeneas.Std katlang_kernel

abbrev Frame := graph.Patterns × Usize

variable {g : graph.Graph} {xs ys zs : List graph.Pattern}

theorem Expansion.unique (a : Expansion g xs zs) (b : Expansion g xs ys) : zs = ys := by
  induction a generalizing ys with
  | empty => cases b;rfl
  | @node p tail children below rest source kid siblings down across =>
    cases b with
    | @node _ _ items xs ys read tree after =>
      have same : children = items := by
        unfold Patterns.Contents at source read
        cases h : Patterns.child p with
        | none =>
          simp [h] at source read
          exact source.trans read.symm
        | some i =>
          rw [h] at source read
          obtain ⟨_,s,rfl⟩ := source
          obtain ⟨_,t,rfl⟩ := read
          cases Option.some.inj (s.symm.trans t)
          rfl
      subst items
      rw [down tree,across after]

private theorem remaining (all : Expansion g xs ys) (n : Nat)
    (tail : Expansion g (xs.drop n) zs) : zs.length ≤ ys.length := by
  induction n generalizing xs ys with
  | zero =>
    rw [List.drop_zero] at tail
    exact Nat.le_of_eq (congrArg List.length (tail.unique all))
  | succ n ih =>
    cases all with
    | empty => simp only [List.drop_nil] at tail; cases tail; exact Nat.le_refl _
    | node _ _ rest =>
      rw [List.drop_succ_cons] at tail
      have := ih rest tail
      simp only [List.length_cons,List.length_append]
      omega

def Size (g : graph.Graph) (id : graph.Patterns) (n : Nat) :=
  ∃ v ps, g.patterns.val[id.val]? = some v ∧ Expansion g v.val ps ∧ ps.length = n

inductive Column (g : graph.Graph) : List Frame → Prop where
  | empty : Column g []
  | next {id i} {fs : List Frame} {n} : Size g id n → (∀ f ∈ fs, ∀ k, Size g f.1 k → n < k) →
      Column g fs → Column g ((id,i)::fs)

variable {fs : List Frame} {id : graph.Patterns} {i : Usize}

private theorem size_unique {m n} (a : Size g id m) (b : Size g id n) : m = n := by
  obtain ⟨_,_,p,x,rfl⟩ := a
  obtain ⟨_,_,q,y,rfl⟩ := b
  cases Option.some.inj (p.symm.trans q)
  rw [x.unique y]

theorem Column.fits (h : Column g fs) : fs.length ≤ Usize.max := by
  have inv : (fs.map (fun x => x.1.val)).Nodup ∧
      ∀ f ∈ fs, ∃ n, Size g f.1 n := by
    induction h with
    | empty => simp
    | @next j k us n here above _ ih =>
      refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_⟩
      · intro mem
        obtain ⟨f,get,eq⟩ := List.mem_map.mp mem
        have same : f.1 = j := UScalar.eq_of_val_eq eq
        exact (Nat.lt_irrefl n) (above f get n (by rw [same]; exact here))
      · intro f mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨n,here⟩
        exact ih.2 _ later
  have subset : fs.map (fun x => x.1.val) ⊆ List.range g.patterns.val.length := by
    intro j mem
    obtain ⟨f,get,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,read,_⟩ := inv.2 _ get
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp read).choose
  have size := inv.1.length_le_of_subset subset
  simp only [List.length_map,List.length_range] at size
  exact size.trans g.patterns.property

theorem Column.advance (h : Column g ((id,i)::fs)) (j : Usize) :
    Column g ((id,j)::fs) := by
  cases h with
  | next here above tail => exact .next here above tail

theorem Column.descend (h : Column g ((id,i)::fs)) {v : alloc.vec.Vec graph.Pattern}
    {p : graph.Pattern} {j : Usize} {k : graph.Patterns} {w : alloc.vec.Vec graph.Pattern}
    {ps rest : List graph.Pattern} (read : g.patterns.val[id.val]? = some v)
    (suffix : v.val.drop i.val = p :: ps) (childAt : g.patterns.val[k.val]? = some w)
    (link : child p = some k) (inside : Expansion g w.val xs)
    (siblings : Expansion g ps rest) : Column g ((k,0#usize)::(id,j)::fs) := by
  cases h with
  | @next _ _ _ n here above tail =>
    have small : xs.length < n := by
      obtain ⟨_,_,get,exp,rfl⟩ := here
      cases Option.some.inj (read.symm.trans get)
      have walk : Expansion g (v.val.drop i.val) (p::(xs++rest)) := by
        rw [suffix]
        exact .node (by rw [link]; exact ⟨_,childAt,rfl⟩) inside siblings
      have := remaining exp i.val walk
      simp only [List.length_cons,List.length_append] at this
      omega
    refine .next (n := xs.length) ⟨_,_,childAt,inside,rfl⟩ ?_ (.next here above tail)
    intro f mem m size
    rcases List.mem_cons.mp mem with rfl|later
    · exact lt_of_lt_of_eq small (size_unique here size)
    exact lt_trans small (above f later m size)

end RustM4.Patterns
