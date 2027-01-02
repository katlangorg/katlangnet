import Proofs.M4.SourceClauseArrivalVisits
import Proofs.M4.SourceSettlingLists
import Proofs.M4.SourceReplayingView

/-! Price one group by the number of patterns in its expansion. A vector at a root
can be expensive. Only vectors that another pattern opens need the smaller bound. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

def mass (g : graph.Graph) := (g.patterns.val.map fun v => v.val.length).sum

def weight (w : Nat → Nat) (ps : List graph.Pattern) :=
  ps.length + total w (children ps)

/-- The selected group may be read. Its expansion fits in the physical table. -/
def Link (g : graph.Graph) (w : Nat → Nat) (O : List Nat) (j : Nat) :=
  j < g.patterns.val.length ∧ j ∉ O ∧ w j ≤ mass g

def Links (g : graph.Graph) (w : Nat → Nat) (O : List Nat) (ps : List graph.Pattern) :=
  ∀ j ∈ children ps, Link g w O j

structure Rates (g : graph.Graph) (w : Nat → Nat) (O : List Nat) : Prop where
  measured : ∀ i v, g.patterns.val[i]? = some v → w i = weight w v.val
  links : ∀ v ∈ g.patterns.val, Links g w O v.val

def Sound (g : graph.Graph) := ∃ w, Rates g w []

theorem weight_append : weight w (ps ++ qs) = weight w ps + weight w qs := by
  simp only [weight,children,List.length_append,List.filterMap_append,total,List.map_append,
    List.sum_append]
  omega

theorem leaf (none : Patterns.child p = Option.none) :
    weight w [p] = 1 ∧ Links g w O [p] := by simp [weight,Links,children,none,total]

theorem group (down : Patterns.child p = some k) :
    weight w [p] = 1 + w k.val ∧ (Links g w O [p] ↔ Link g w O k.val) := by
  simp [weight,Links,children,down,total]

theorem Links.append (one : Links g w O ps) (two : Links g w O qs) : Links g w O (ps ++ qs) := by
  intro j hit
  rw [children,List.filterMap_append,List.mem_append] at hit
  exact hit.elim (one j) (two j)

theorem Links.part (one : Links g w O ps) (sub : qs ⊆ ps) : Links g w O qs := by
  intro j hit
  obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp hit
  exact one _ (List.mem_filterMap.mpr ⟨p,sub mem,eq⟩)

theorem Links.item (one : Links g w O ps) (mem : p ∈ ps) : Links g w O [p] :=
  one.part (by simpa using mem)

theorem Links.relax {P} (one : Links g w O ps) (sub : P ⊆ O) : Links g w P ps :=
  fun _ hit => have q := one _ hit; ⟨q.1,fun mem => q.2.1 (sub mem),q.2.2⟩

theorem Rates.relax {P} (r : Rates g w O) (sub : P ⊆ O) : Rates g w P :=
  ⟨r.measured,fun _ hit => (r.links _ hit).relax sub⟩

theorem Rates.exact {ps' qs'} (r : Rates g w O) (walk : Visits g ps' qs') :
    total w ps' = total (Ownership.HeadLists.width g) qs' := by
  induction walk with
  | nil => rfl
  | @next i more rest low _ ih =>
    have eq := r.measured _ _ (List.getElem?_eq_getElem low)
    have price : w i = Ownership.HeadLists.width g i + total w (children (row g i)) := by
      simpa only [weight,Ownership.HeadLists.width,row,List.getElem?_eq_getElem low,Option.map_some,Option.getD_some] using eq
    simp only [total,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at ih price ⊢
    omega

theorem initial {l : Loaded} (input : Schedule.Input l) : Sound l.program := by
  obtain ⟨order,safe⟩ := SourceSettling.Order.input_ordered
    SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions input
  let g := l.program
  have each : ∀ i ∈ slotsOf g, ∃ v ys, g.patterns.val[i]? = some v ∧
      Patterns.Expansion g v.val ys ∧ ys.length ≤ mass g := by
    intro i hit
    have read := List.getElem?_eq_getElem (List.mem_range.mp hit)
    exact ⟨_,(SourceSettling.Order.flattened order safe.unique read).choose,read,
      (SourceSettling.Order.flattened order safe.unique read).choose_spec⟩
  choose! v ps read tree len using each
  let w := fun i => (ps i).length
  refine ⟨w,fun i x get => ?_,fun x mem j edge => ?_⟩
  · have hit := List.mem_range.mpr (List.getElem?_eq_some_iff.mp get).choose
    cases Option.some.inj (get.symm.trans (read i hit))
    have priced : ∀ j ∈ children (v i).val, Sized g w j := by
      intro j edge
      have inside := List.mem_range.mpr (order i _ (read i hit) j edge).1
      exact ⟨_,_,read j inside,tree j inside,rfl⟩
    obtain ⟨ys,e,size⟩ := (prior% ScopeForestExpansion Ownership.HeadLists.expand) priced
    exact (congrArg List.length ((tree i hit).unique e)).trans size
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have low := (order i _ get j edge).1
  exact ⟨low,by simp,len j (List.mem_range.mpr low)⟩

end RustM4.Configured.SourceClauseArrival.Nesting
