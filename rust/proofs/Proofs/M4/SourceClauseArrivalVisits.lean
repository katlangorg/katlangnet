import Proofs.M4.SourceClauseArrivalOriginal
import Proofs.M4.SourceClauseArrivalAccepted

/-! Count the nested vectors traversed by an expansion. A vector at a root
is opened once even when many bodies share that root. A vector reached
through two different paths is opened twice. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership Ownership.HeadLists

variable {g : graph.Graph} {ids seen : List Nat} {w : Nat → Nat}

/-- Preorder of the pattern vector handles, including empty vectors. -/
inductive Visits (g : graph.Graph) : List Nat → List Nat → Prop where
  | nil : Visits g [] []
  | next {i more rest} : i < g.patterns.val.length →
      Visits g (HeadLists.children (row g i) ++ more) rest → Visits g (i :: more) (i :: rest)

theorem Visits.unique {zs} (walk : Visits g ids seen) (other : Visits g ids zs) : seen = zs := by
  induction walk generalizing zs with
  | nil => cases other; rfl
  | next _ _ ih => cases other with | next _ more => rw [ih more]

theorem Visits.inside (walk : Visits g ids seen) : seen ⊆ slotsOf g := by
  induction walk with
  | nil => exact List.nil_subset _
  | next low _ ih => exact List.cons_subset.mpr ⟨List.mem_range.mpr low,ih⟩

private theorem Visits.append {more rest} (walk : Visits g ids seen) (next : Visits g more rest) :
    Visits g (ids ++ more) (seen ++ rest) := by
  induction walk with
  | nil => exact next
  | next low _ ih => exact .next low (by rw [List.append_assoc] at ih; exact ih)

theorem opened_expansion {ps xs} (tree : Patterns.Expansion g ps xs) :
    ∃ seen, Visits g (HeadLists.children ps) seen ∧ xs.length = ps.length + total (width g) seen := by
  induction tree with
  | empty => exact ⟨[],.nil,rfl⟩
  | @node p ps cs below rest link _ _ one two =>
    obtain ⟨vs,walk,size⟩ := one
    obtain ⟨ws,tail,len⟩ := two
    unfold Patterns.Contents at link
    cases child : Patterns.child p with
    | none =>
      rw [child] at link
      change cs = [] at link
      subst cs
      cases walk
      refine ⟨ws,by simpa [HeadLists.children,child] using tail,?_⟩
      simp only [total,List.length_cons,List.length_append,List.length_nil,List.map_nil,
        List.sum_nil] at size len ⊢
      omega
    | some j =>
      rw [child] at link
      obtain ⟨v,read,rfl⟩ := link
      have at_ : row g j.val = v.val := by simp [row,read]
      have kids : HeadLists.children (p::ps) = j.val :: HeadLists.children ps := by simp [HeadLists.children,child]
      refine ⟨j.val :: (vs ++ ws),?_,?_⟩
      · rw [kids]
        exact .next (List.getElem?_eq_some_iff.mp read).choose (by rw [at_]; exact walk.append tail)
      simp only [List.length_cons,List.length_append,total,List.map_cons,List.sum_cons,
        List.map_append,List.sum_append] at size len ⊢
      rw [width,at_]
      omega

theorem visits_of (price : ∀ i ∈ ids, Sized g w i) :
    ∃ seen, Visits g ids seen ∧ total w ids = total (width g) seen := by
  induction ids with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons i ids ih =>
    obtain ⟨⟨v,ps,read,tree,size⟩,next⟩ := List.forall_mem_cons.mp price
    obtain ⟨vs,walk,exactSize⟩ := opened_expansion tree
    obtain ⟨ws,tail,eq⟩ := ih next
    have at_ : row g i = v.val := by simp [row,read]
    refine ⟨i :: (vs ++ ws),.next (List.getElem?_eq_some_iff.mp read).choose
      (by rw [at_]; exact walk.append tail),?_⟩
    simp only [total,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at exactSize eq ⊢
    rw [width,at_]
    omega

/-- Only visits after the first visit to the same vector. -/
def repeats (g : graph.Graph) (seen : List Nat) : Nat :=
  total (width g) (seen.diff seen.dedup)

theorem Visits.charge (walk : Visits g ids seen) :
    total (width g) seen ≤ (g.patterns.val.map fun v => v.val.length).sum + repeats g seen := by
  have split : seen.Perm (seen.dedup ++ seen.diff seen.dedup) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append,List.count_diff]
    have := (List.dedup_sublist seen).subperm.count_le i
    omega
  have stored : seen.dedup.Subperm (slotsOf g) :=
    (List.nodup_dedup _).subperm fun _ hit => walk.inside (List.mem_dedup.mp hit)
  rw [← all_widths,repeats,total,(split.map _).sum_eq,List.map_append,List.sum_append]
  exact Nat.add_le_add_right (subcost stored _) _

/-- A new parameter handle in the order of the first scope build. -/
def Changed (l : Loaded) (a : Analysis) (i : Nat) : Prop :=
  ∃ j ∈ a.scopes.order.val, ∃ x, a.program.bodies.val[j.val]? = some x ∧
    x.parameters.val = i ∧ ¬DeclaredHead l.program x.parameters

open Classical
noncomputable def changed (l : Loaded) (a : Analysis) :=
  (slotsOf a.program).filter fun i => decide (Changed l a i)

theorem changed_once (l a) : (changed l a).Nodup := List.nodup_range.filter _

theorem changed_of {l a i} (hit : i ∈ changed l a) : Changed l a i :=
  of_decide_eq_true (List.mem_filter.mp hit).2

theorem Analyzed.changed_sizes {l a} (first : Analyzed l a) :
    ∃ w, ∀ i ∈ changed l a, Sized a.program w i := by
  have stored : ∀ i ∈ changed l a, ∃ v ps, a.program.patterns.val[i]? = some v ∧
      Patterns.Expansion a.program v.val ps := by
    intro i hit
    obtain ⟨j,_,x,at_,rfl,new⟩ := changed_of hit
    obtain ⟨_,_,_,ps,v,get,tree⟩ := first.listed x (List.mem_of_getElem? at_) new
    exact ⟨v,ps,get,tree⟩
  choose! v ps read tree using stored
  let w := fun i => (ps i).length
  exact ⟨w,fun i hit => ⟨_,_,read i hit,tree i hit,rfl⟩⟩

theorem Analyzed.changed_cost {l a} (first : Analyzed l a) :
    ∃ k seen, Visits a.program (changed l a) seen ∧
      total k (slotsOf a.program) ≤ total (width a.program) seen ∧
      ∀ x ∈ a.program.bodies.val, ¬DeclaredHead l.program x.parameters →
        ∃ ps, NamesAt a.program x.parameters ps ∧ ps.length ≤ k x.parameters.val := by
  obtain ⟨w,priced⟩ := first.changed_sizes
  obtain ⟨seen,walk,paid⟩ := visits_of priced
  refine ⟨fun i => if i ∈ changed l a then w i else 0,seen,walk,
    ((prior% ScopeForestBudget Ownership.HeadLists.reserve) List.nodup_range w _).trans paid.le,?_⟩
  intro x mem new
  obtain ⟨j,here,body,_,_,get,_⟩ := first.listed x mem new
  have hit : x.parameters.val ∈ changed l a :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp get).choose,
      decide_eq_true (show Changed l a x.parameters.val from ⟨j,here,x,body,rfl,new⟩)⟩
  obtain ⟨_,_,read,tree,size⟩ := priced _ hit
  exact ⟨_,⟨_,read,tree⟩,by simp [hit,size]⟩

end RustM4.Configured.SourceClauseArrival
