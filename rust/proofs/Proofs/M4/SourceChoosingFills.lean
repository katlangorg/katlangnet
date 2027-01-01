import Proofs.M4.SourceChoosingClosing

/-! What a finished piece of a merge leaves. It adds patterns to one open
list, stores further lists that are closed, and pays for each of them with a
name or a group that no other piece can use again. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- One step for a group and one for each of its items. -/
def width (g : graph.Graph) (c : Nat) : Nat :=
  (match g.patterns.val[c]? with | some v => v.val.length | none => 0) + 1

theorem width_eq {g : graph.Graph} {c : Nat} {v : alloc.vec.Vec graph.Pattern}
    (h : g.patterns.val[c]? = some v) : width g c = v.val.length + 1 := by simp [width,h]

/-- A piece of a merge adds `zs` to the list `parent` while the lists in `o`
are open. It starts with the names `ws` and the groups `rs`. -/
structure Fills (g : graph.Graph) (ns : List Nat) (o : Nat → Prop) (parent : Nat) (a : graph.Graph)
    (ws rs : List Nat) (b : graph.Graph) (ws' rs' : List Nat) (zs : List graph.Pattern) : Prop where
  program : b = {a with patterns := b.patterns}
  count : a.patterns.val.length ≤ b.patterns.val.length
  lists : b.patterns.val.length + rs'.length ≤ a.patterns.val.length + rs.length
  less : (rs'.map (width g)).sum ≤ (rs.map (width g)).sum
  kept : Keeps a b (· = parent)
  filled : ∀ v, a.patterns.val[parent]? = some v → ∃ w, b.patterns.val[parent]? = some w ∧ w.val = v.val ++ zs
  weight : ∃ n, Sure b o zs n ∧ n + ws'.length + rs'.length ≤ ws.length + rs.length
  listed : Listed ns zs
  fresh : ∀ (i : Nat) v, a.patterns.val.length ≤ i → b.patterns.val[i]? = some v →
    Listed ns v.val ∧ ∃ n, n ≤ ws.length + rs.length ∧ Sure b o v.val n

variable {g a b c d : graph.Graph} {ns ws rs ws' rs' ws'' rs'' : List Nat} {o : Nat → Prop} {parent : Nat}
  {ys zs qs : List graph.Pattern} {q : graph.Pattern} {v w : alloc.vec.Vec graph.Pattern} {new : graph.Patterns} {n k : Nat}

theorem Fills.refl (g : graph.Graph) (ns : List Nat) (o : Nat → Prop) (parent : Nat) (a : graph.Graph)
    (ws rs : List Nat) : Fills g ns o parent a ws rs a ws rs [] where
  program := rfl
  count := le_rfl
  lists := le_rfl
  less := le_rfl
  kept := .refl a _
  filled v h := ⟨v,h,by simp⟩
  weight := ⟨0,.nil,by omega⟩
  listed := fun _ no => absurd no List.not_mem_nil
  fresh i v late read := by have := (List.getElem?_eq_some_iff.mp read).1; omega

theorem Fills.trans (x : Fills g ns o parent a ws rs b ws' rs' ys) (y : Fills g ns o parent b ws' rs' c ws'' rs'' zs)
    (here : o parent) (low : parent < a.patterns.val.length) :
    Fills g ns o parent a ws rs c ws'' rs'' (ys ++ zs) := by
  have keep : Keeps b c o := y.kept.wider fun i eq => eq ▸ here
  obtain ⟨m,one,le⟩ := x.weight
  obtain ⟨n,two,le'⟩ := y.weight
  refine ⟨by rw [y.program,x.program],x.count.trans y.count,y.lists.trans x.lists,y.less.trans x.less,
    x.kept.trans y.kept,?_,⟨m+n,(one.step keep).append two,by omega⟩,x.listed.append y.listed,?_⟩
  · intro v read
    obtain ⟨w,at',eq⟩ := x.filled v read
    obtain ⟨z,found,same⟩ := y.filled w at'
    exact ⟨z,found,by rw [same,eq]; simp⟩
  · intro i v late read
    by_cases old : i < b.patterns.val.length
    · obtain ⟨w,at'⟩ : ∃ w, b.patterns.val[i]? = some w := ⟨_,List.getElem?_eq_getElem old⟩
      cases Option.some.inj ((y.kept i w (by omega) at').symm.trans read)
      obtain ⟨names,k,few,sure⟩ := x.fresh i _ late at'
      exact ⟨names,k,few,sure.step keep⟩
    · obtain ⟨names,k,few,sure⟩ := y.fresh i v (by omega) read
      exact ⟨names,k,by omega,sure⟩

/-- A new name goes to the open list. -/
theorem Fills.leaf (put : Put a parent v q b) (read : a.patterns.val[parent]? = some v)
    (leaf : Patterns.child q = none) (names : Listed ns [q]) {x : Nat} (mem : x ∈ ws) :
    Fills g ns o parent a ws rs b (ws.erase x) rs [q] := by
  have size := List.length_erase_of_mem mem
  have some := List.length_pos_of_mem mem
  have count := put.count
  refine ⟨put.program,by omega,by omega,le_rfl,put.kept,?_,⟨1,.leaf leaf,by omega⟩,names,?_⟩
  · intro u at'
    cases Option.some.inj (read.symm.trans at')
    exact put.added
  · intro i u late at'
    have := (List.getElem?_eq_some_iff.mp at').1
    omega

/-- What the step after a finished group does to the parent. -/
structure Ends (o : Nat → Prop) (parent : Nat) (b c : graph.Graph) (qs : List graph.Pattern) (k : Nat) : Prop where
  program : c = {b with patterns := c.patterns}
  count : c.patterns.val.length = b.patterns.val.length
  kept : Keeps b c (· = parent)
  filled : ∀ v, b.patterns.val[parent]? = some v → ∃ w, c.patterns.val[parent]? = some w ∧ w.val = v.val ++ qs
  sure : Sure b o qs k

theorem Ends.nothing (b : graph.Graph) : Ends o parent b b [] 0 :=
  ⟨rfl,rfl,.refl b _,fun v h => ⟨v,h,by simp⟩,.nil⟩

theorem Ends.put (put : Put b parent v q c) (read : b.patterns.val[parent]? = some v) (sure : Sure b o [q] k) :
    Ends o parent b c [q] k := by
  refine ⟨put.program,put.count,put.kept,?_,sure⟩
  intro u at'
  cases Option.some.inj (read.symm.trans at')
  exact put.added

/-- A group gets its own list. The list is closed before its parent grows. -/
theorem Fills.group {e : alloc.vec.Vec graph.Pattern} (laid : Laid a e new b) (empty : e.val = [])
    (inner : Fills g ns (fun i => o i ∨ i = a.patterns.val.length) a.patterns.val.length b ws (rs.erase n) c ws' rs' zs)
    (weigh : ∀ m, Sure c (fun i => o i ∨ i = a.patterns.val.length) zs m → k ≤ m + 1) (ends : Ends o parent c d qs k)
    (names : Listed ns qs) (mem : n ∈ rs) (here : o parent) (low : parent < a.patterns.val.length) :
    Fills g ns o parent a ws rs d ws' rs' qs := by
  obtain ⟨w0,stored,twins⟩ := laid.added
  rw [empty] at twins
  cases twins' : w0.val with
  | cons x xs => rw [twins'] at twins; cases twins
  | nil =>
  have size := List.length_erase_of_mem mem
  have some := List.length_pos_of_mem mem
  have grown : b.patterns.val.length = a.patterns.val.length + 1 := by rw [stored]; simp
  have old : ∀ (i : Nat) x, a.patterns.val[i]? = Option.some x → b.patterns.val[i]? = Option.some x := by
    intro i x read
    rw [stored,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1,read]
  have keep : Keeps c d o := ends.kept.wider fun i eq => eq ▸ here
  have total : (rs.map (width g)).sum = width g n + ((rs.erase n).map (width g)).sum := by
    exact (List.sum_map_erase (width g) mem).symm
  obtain ⟨m,sure,le⟩ := inner.weight
  have few := weigh m sure
  have count := inner.count
  have lists := inner.lists
  have less := inner.less
  have same := ends.count
  refine ⟨by rw [ends.program,inner.program,laid.program],by omega,by omega,by omega,?_,?_,
    ⟨k,ends.sure.step keep,by omega⟩,names,?_⟩
  · intro i x ne read
    have lt := (List.getElem?_eq_some_iff.mp read).1
    exact ends.kept i x ne (inner.kept i x (by omega) (old i x read))
  · intro x read
    have := inner.kept parent x (by omega) (old parent x read)
    exact ends.filled x this
  · intro i x late read
    have lt := (List.getElem?_eq_some_iff.mp read).1
    obtain ⟨y,at'⟩ : ∃ y, c.patterns.val[i]? = Option.some y := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    cases Option.some.inj ((ends.kept i y (by omega) at').symm.trans read)
    by_cases eq : i = a.patterns.val.length
    · subst eq
      obtain ⟨z,found,content⟩ := inner.filled w0 (by rw [stored]; simp)
      cases Option.some.inj (found.symm.trans at')
      rw [twins'] at content
      simp only [List.nil_append] at content
      rw [content]
      exact ⟨inner.listed,m,by omega,(sure.close fun _ h => .inl h).step keep⟩
    · obtain ⟨names,j,few,sure⟩ := inner.fresh i _ (by omega) at'
      exact ⟨names,j,by omega,(sure.close fun _ h => .inl h).step keep⟩

end RustM4.Configured.SourceChoosing
