import Proofs.M4.SourceClauseArrivalStages

/-! A non-flat replacement comes from a selected answer. Distinct handles cannot spend the same answer index. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open SourceFinalSurvey
open Ownership (DeclaredHead)

private theorem sized_paid {a : signature.Answer} {n} (sized : Sized g w a.patterns.val)
    (bill : Paid h n a)
    (same : g.patterns = h.patterns) :
    w a.patterns.val ≤ Ownership.HeadLists.width g a.patterns.val + n := by
  obtain ⟨ps,⟨⟨v,read,tree⟩,_⟩,le⟩ := bill
  have hit : g.patterns.val[a.patterns.val]? = some v := by rw [same]; exact read
  have size : Sized g (fun _ => ps.length) a.patterns.val :=
    ⟨v,ps,hit,along (fun _ _ => by rw [same]; exact id) tree,rfl⟩
  obtain ⟨seen,walk,exactSize⟩ := visits_of (ids := [a.patterns.val]) (fun i mem => by
    cases List.mem_singleton.mp mem; exact size)
  obtain ⟨_,other,cost⟩ := visits_of (ids := [a.patterns.val]) (fun i mem => by
    cases List.mem_singleton.mp mem; exact sized)
  rw [← walk.unique other,← exactSize] at cost
  simp [total] at cost
  rwa [cost,Ownership.HeadLists.width,row,same]

private theorem sized_flat (sized : Sized g w i) (same : h.patterns.val <+: g.patterns.val)
    (read : h.patterns.val[i]? = some v) (none : children v.val = []) :
    w i ≤ Ownership.HeadLists.width g i := by
  have hit := Clauses.CopyWalk.at_old same read
  obtain ⟨_,_,orig,path,size⟩ := sized
  cases Option.some.inj (orig.symm.trans hit)
  obtain ⟨_,walk,exactSize⟩ := opened_expansion path
  rw [none] at walk
  cases walk
  simp [total] at exactSize
  unfold Ownership.HeadLists.width
  simp [row,hit]
  omega

theorem Rates.flat (r : Rates g w []) (same : h.patterns.val <+: g.patterns.val)
    (read : h.patterns.val[i]? = some v) (none : children v.val = []) :
    w i ≤ Ownership.HeadLists.width g i := by
  have hit := Clauses.CopyWalk.at_old same read
  rw [r.measured i v hit]
  simp [weight,total,none,Ownership.HeadLists.width,row,hit]

/-- Keys not in the account are free. They include every answer that only binds names. -/
def Invoice (g : graph.Graph) (c : signature.Selection) : Prop :=
  ∃ (w : Nat → Nat) (keys : List Nat), Covered g w c.answers ∧
    (∀ i, i ∉ keys → w i = 0) ∧ total w keys ≤ mass g

def Draws (w f u : Nat → Nat) (c : signature.Selection) (keys : List Nat) (i : Nat) :=
  w i ≤ f i ∨ ∃ j ∈ keys, ∃ a : signature.Answer,
    c.answers.val[j]? = some (some a) ∧ a.patterns.val = i ∧ w i ≤ f i + u j

theorem charge {w f u : Nat → Nat} {c : signature.Selection} {ids keys}
    (once : ids.Nodup) (available : ∀ i ∈ ids, Draws w f u c keys i) :
    total w ids ≤ total f ids + total u keys := by
  induction ids generalizing keys with
  | nil => simp [total]
  | cons i ids ih =>
    obtain ⟨out,once⟩ := List.nodup_cons.mp once
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp available
    simp only [total,List.map_cons,List.sum_cons]
    rcases one with small | ⟨k,hit,a,slot,handle,limit⟩
    · have h := ih once rest
      unfold total at h
      omega
    have later : ∀ j ∈ ids, Draws w f u c (keys.erase k) j := by
      intro j mem
      rcases rest j mem with small | ⟨l,here,b,get,id,cap⟩
      · exact .inl small
      have ne : l ≠ k := by
        rintro rfl
        cases Option.some.inj (Option.some.inj (slot.symm.trans get))
        exact out (handle ▸ id.symm ▸ mem)
      exact .inr ⟨l,(List.mem_erase_of_ne ne).mpr here,b,get,id,cap⟩
    have h := ih once later
    have eq := ((List.perm_cons_erase hit).map u).sum_eq
    simp only [List.map_cons,List.sum_cons] at eq
    unfold total at h
    omega

theorem invoice {b : Analysis} (x : Run b) (forms : Invoice x.ready x.choice)
    (plans : SourceFinalPlans.PlansAt b)
    (choose : signature.complete x.detected b.scopes b.facts x.map x.first.selection x.meter =
      .ok (x.picked,b.selection,x.charged))
    (tables : g.patterns = b.program.patterns) {ids : List Nat}
    (sized : ∀ i ∈ ids, Sized g w i) (once : ids.Nodup) (inside : ids ⊆ slotsOf g)
    (source : ∀ i ∈ ids, ∃ (j : Nat) (y z : graph.Algorithm), x.detected.bodies.val[j]? = some y ∧
      b.program.bodies.val[j]? = some z ∧ z.parameters.val = i ∧
      ¬DeclaredHead x.first.program z.parameters) :
    total w ids ≤ mass g + mass g := by
  obtain ⟨u,keys,bill,off,small⟩ := forms
  obtain ⟨after,own⟩ := prepared x bill
  obtain ⟨lists,applied⟩ := staged x choose
  have same := tables.trans lists
  have middle := (prior% SourceFinalSurveyReplay Configured.SourceFinalSurvey.phases) x
  obtain ⟨_,_,_,_,_,replay,_⟩ := middle
  have included : x.ready.patterns.val <+: g.patterns.val := by rw [same]; exact (resolved_adds replay).patterns
  have amount : mass x.ready ≤ mass g := by
    obtain ⟨other,eq⟩ := included
    simp [mass,← eq]
  have width : total (Ownership.HeadLists.width g) ids ≤ mass g := by
    unfold mass
    rw [← all_widths]
    exact Ownership.subcost (once.subperm inside) _
  refine (charge (c := b.selection) once ?_).trans (Nat.add_le_add width (small.trans amount))
  intro i hit
  obtain ⟨j,y,z,get,read,rfl,new⟩ := source _ hit
  rcases applied _ _ _ get read with eq | plan
  · have det := detected_of x.mapped x.clean
    obtain ⟨_,_,_,detect,_⟩ := x.mapped
    have high := (SourceKeeping.detected_lists (detect x.clean)).lists y (List.mem_of_getElem? get)
    rcases high with ⟨p,mem,prior⟩ | high
    · exact (new ⟨p,mem,.inl (eq.trans prior).symm⟩).elim
    have known := ((prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_detected_handles)
      x.mapped x.clean).bodies y (List.mem_of_getElem? get)
    have found := List.getElem?_eq_getElem known.2.2.1
    rw [eq] at hit ⊢
    refine .inl (sized_flat (sized _ hit) (x.selected.1.patterns.trans included) found
      (List.filterMap_eq_nil_iff.mpr ?_))
    intro p mem
    obtain ⟨_,kind⟩ := det.flat _ _ high found p mem
    simp [Patterns.child,kind]
  rcases from_plan plans _ plan with orig | ⟨a,mem,eq⟩
  · rw [own] at orig
    obtain ⟨_,at_,flat⟩ := flat_own x _ orig
    exact .inl (sized_flat (sized _ hit) included at_ flat)
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp mem
  have bound := sized_paid (w := w) (g := g) (by rw [eq]; exact sized _ hit) (after k a slot) same
  rw [eq] at bound
  by_cases yes : k ∈ keys
  · exact .inr ⟨k,yes,a,slot,congrArg UScalar.val eq,bound⟩
  rw [off k yes,Nat.add_zero] at bound
  exact .inl bound

end RustM4.Configured.SourceClauseArrival.Nesting
