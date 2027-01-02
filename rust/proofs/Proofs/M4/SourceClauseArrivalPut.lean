import Proofs.M4.SourceClauseArrivalRates
import Proofs.M4.SourceRootingPlaces

/-! Only the current destination changes on a push. No pointer can yet name it. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

private theorem sum_set (xs : List (alloc.vec.Vec graph.Pattern)) (hit : xs[i]? = some v)
    (len : z.val.length = v.val.length + 1) :
    ((xs.set i z).map (·.val.length)).sum = (xs.map (·.val.length)).sum + 1 := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      cases hit
      simp only [List.set_cons_zero,List.map_cons,List.sum_cons,len]
      omega
    | succ i =>
      have := ih (i := i) hit
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons]
      omega

def Retained (g h : graph.Graph) : Prop :=
  ∀ x ∈ g.patterns.val, ∃ y ∈ h.patterns.val, x.val ⊆ y.val

theorem extended (step : g.patterns.val <+: h.patterns.val) : Retained g h :=
  fun x m => ⟨x,step.subset m,fun _ h => h⟩

theorem Rates.put (r : Rates g w O) (ps : Links g w O [p]) (top : k.val ∈ O)
    (low : k.val < g.patterns.val.length) (call : signature.shapes.put g k p = .ok h) :
    ∃ u, Rates h u O ∧ Retained g h ∧ g.patterns.val.length = h.patterns.val.length ∧
      mass h = mass g + 1 ∧ u k.val = w k.val + weight w [p] ∧ (∀ i, i ≠ k.val → u i = w i) ∧
      ∀ i, i ≠ k.val → Flat g i → Flat h i := by
  have read := List.getElem?_eq_getElem low
  unfold signature.shapes.put at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,read] at call
  obtain ⟨z,push,call⟩ := returned call
  have set : h.patterns.val = g.patterns.val.set k.val z := by
    cases Result.ok_injective call
    exact RustM3.write_val _ _ _
  have added := Host.pushedAny push
  have len : g.patterns.val.length = h.patterns.val.length := by simp [set]
  have size : mass h = mass g + 1 := by
    unfold mass
    rw [set]
    exact sum_set _ read (by simp [added])
  let u := fun j => if j = k.val then w j + weight w [p] else w j
  have same : ∀ i, i ≠ k.val → u i = w i := fun i ne => ite_eq_right ne
  have move : ∀ {xs}, Links g w O xs → Links h u O xs ∧ weight u xs = weight w xs :=
    fun prev => prev.move len.le (by omega) fun j link =>
      ⟨same j (fun eq => link.2.1 (eq ▸ top)),link.2.1⟩
  have prev := r.links _ (List.getElem_mem low)
  have now : Links g w O z.val := by rw [added]; exact prev.append ps
  have get : h.patterns.val[k.val]? = some z := by rw [set,List.getElem?_set_self low]
  refine ⟨u,⟨?_,?_⟩,?_,len,size,by simp [u],same,?_⟩
  case refine_4 =>
    rintro i ne ⟨v,read,none⟩
    exact ⟨v,by rw [set,List.getElem?_set_ne (Ne.symm ne),read],none⟩
  · intro j y hit
    by_cases at_ : j = k.val
    · subst j
      cases Option.some.inj (hit.symm.trans get)
      rw [(move now).2,added,weight_append]
      simp only [u,ite_true,r.measured _ _ read]
    rw [set,List.getElem?_set_ne (Ne.symm at_)] at hit
    rw [same _ at_,(move (r.links y (List.mem_of_getElem? hit))).2,r.measured j y hit]
  · intro y mem
    rw [set] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact (move (r.links y old)).1
    exact (move now).1
  intro x mem
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
  by_cases where_ : k.val = j
  · subst j
    cases Option.some.inj (at_.symm.trans read)
    exact ⟨z,List.mem_of_getElem? get,by rw [added]; exact List.subset_append_left _ _⟩
  exact ⟨x,List.mem_iff_getElem?.mpr ⟨j,by rw [set,List.getElem?_set_ne where_,at_]⟩,fun _ h => h⟩

private theorem lighter (pairs : List.Forall₂ Same ps qs) : weight w ps ≤ weight w qs := by
  induction pairs with
  | nil => exact le_rfl
  | @cons p q ps qs first _ ih =>
    change weight w ([p] ++ ps) ≤ weight w ([q] ++ qs)
    rw [weight_append,weight_append]
    refine Nat.add_le_add ?_ ih
    rcases first with empty | eq
    · simp [weight,children,empty,total]
    simp only [weight,children,List.filterMap_cons,eq]
    exact le_rfl

theorem items {t : Slice graph.Pattern} (run : graph.Graph.items g l = .ok t) :
    ∃ v, g.patterns.val[l.val]? = some v ∧ t.val = v.val := by
  obtain ⟨v,read,eq⟩ := (prior% SourceRootingPlaces Configured.SourceRooting.items_read) run
  exact ⟨v,read,eq.symm⟩

theorem closed {b} (r : Rates g w O) (valid : Links g w O [p])
    (down : Patterns.child p = some l) (free : Link g w O k.val)
    (call : signature.shapes.close g p k = .ok b) :
    ∀ q, b = some q → Links g w O [q] ∧ weight w [q] ≤ w k.val + 1 := by
  have old := ((group down).2.mp valid).1
  have first := List.getElem?_eq_getElem old
  have read := List.getElem?_eq_getElem free.1
  have grouped : ∀ q, Patterns.child q = some k → Links g w O [q] ∧ weight w [q] ≤ w k.val + 1 := by
    intro q child
    obtain ⟨eq,ok⟩ := group (g := g) (O := O) (w := w) child
    exact ⟨ok.mpr free,by omega⟩
  unfold signature.shapes.close at call
  obtain ⟨s,get,call⟩ := returned call
  obtain ⟨_,at_,eq⟩ := items get
  cases Option.some.inj (at_.symm.trans read)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call
    exact fun _ e => nomatch e
  obtain ⟨same,test,call⟩ := returned call
  split at call
  · rename_i yes
    obtain ⟨_,run,pairs⟩ := SourceScheduledSettlement.finishes (unchanged_runs down first read)
    cases Result.ok_injective (run.symm.trans test)
    cases Result.ok_injective call
    intro q sameItem; cases sameItem
    have := lighter (w := w) (pairs yes)
    rw [← r.measured _ _ read,← r.measured _ _ first] at this
    obtain ⟨cost,_⟩ := group (g := g) (O := O) (w := w) down
    exact ⟨valid,by omega⟩
  cases kind : p.kind <;> simp only [Patterns.child,kind] at down <;> cases down
  all_goals simp only [kind,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true] at call
  ·
    obtain ⟨o,one,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      intro q sameItem; cases sameItem
      exact grouped _ rfl
    | some q =>
      cases Result.ok_injective call
      intro t sameItem; cases sameItem
      obtain ⟨_,run,alone⟩ := SourceScheduledSettlement.finishes (singleton_runs s)
      cases Result.ok_injective (run.symm.trans one)
      have single := alone q rfl
      rw [eq] at single
      rw [← single,← r.measured _ _ read]
      exact ⟨r.links _ (List.getElem_mem _),by omega⟩
  all_goals
    cases Result.ok_injective call
    intro q sameItem; cases sameItem
    exact grouped _ rfl

end RustM4.Configured.SourceClauseArrival.Nesting
