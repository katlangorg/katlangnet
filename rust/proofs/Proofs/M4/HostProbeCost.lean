import Proofs.M4.HostVisitHistory

/-! A reused visit needs only the incoming scan. A fresh visit
can remove exactly one matching key from the cover. Supersets
and repeated keys in the supplied allowance are harmless. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel Structural ParentGraph

variable {g : graph.Graph} {d : Network} {root q : Part} {ps xs : List Part}
    {v : Validation} {keys spent spare : List ContextKey}
    {p tail : Path} {b : Bool} {t : catalog.Catalog} {w : Meter} {n : Nat}

theorem prior_cost (prior : History d root v keys spent spare (q::ps))
    (tour : Tour d [] [root] xs) (unique : Contexts v.chains)
    (probe : ProbeCost g d root v q p b t w n)
    (cut : Regions.Cut g (fun a => Regions.External g d a q) p tail)
    (old : (q,tail) ∈ spent) :
    b = false ∧ Pays v.clock w (n * p.length) 0 := by
  have active : Multiple d root q ∨ 1 < v.regions.lists.val.length := by
    rcases Nat.lt_or_ge 1 v.regions.lists.val.length with many|small
    · exact .inr many
    exact .inl (prior.repeat_key tour (List.mem_map.mpr ⟨_,old,rfl⟩) small)
  obtain ⟨r,code,hit⟩ := prior.stored _ old active
  obtain ⟨j,_,other,selected,price,_⟩ := probe.entry active
  cases selected.only cut
  cases unique.number code other
  exact price hit

theorem charge_key (prior : History d root v keys spent spare (q::ps))
    (tour : Tour d [] [root] xs) (unique : Contexts v.chains)
    (seen : Reached d root q) (lookup : Lookup g d root v q p b t w)
    (probe : ProbeCost g d root v q p b t w n)
    (cut : Regions.Cut g (fun a => Regions.External g d a q) p tail)
    (empty : v.regions.lists.val.length ≤ 1 → tail = [])
    (listed : (q,tail) ∈ keys) :
    (b = false ∧ Pays v.clock w (n * p.length) 0) ∨
    ∃ before after, spare = before ++ (q,tail) :: after ∧
      Pays v.clock w (n * p.length) 3 ∧
      (b = true → History d root {v with visited := t,clock := w}
        keys (spent ++ [(q,tail)]) (before ++ after) (destinations d q ++ ps)) := by
  rcases prior.accounted _ listed with old|fresh
  · exact .inl (prior_cost prior tour unique probe cut old)
  obtain ⟨before,after,eq⟩ := List.append_of_mem fresh
  refine .inr ⟨before,after,eq,probe.paid,?_⟩
  intro yes
  obtain ⟨_,_,noted,_⟩ := lookup.answer (lookup.more yes)
  have past := prior.move (z := {v with visited := t,clock := w}) rfl
    ⟨[],by simp⟩ noted.noted.kept
  refine ⟨?_,?_,?_⟩
  · intro x member
    rcases prior.accounted _ member with prev|unused
    · exact .inl (List.mem_append_left _ prev)
    rw [eq,List.mem_append,List.mem_cons] at unused
    rcases unused with left|rfl|right
    · exact .inr (List.mem_append_left _ left)
    · exact .inl (by simp)
    exact .inr (List.mem_append_right _ right)
  · intro x member
    rcases List.mem_append.mp member with prev|last
    · exact past.stored x prev
    cases List.mem_singleton.mp last
    intro active
    obtain ⟨_,_,code,selected,_,stored⟩ := probe.entry active
    cases selected.only cut
    exact ⟨_,code,stored yes⟩
  intro small
  obtain ⟨single,blank,reached,flow⟩ := prior.simple small
  have novel : q ∉ spent.map Prod.fst := by
    intro hit
    obtain ⟨⟨a,path⟩,member,eq'⟩ := List.mem_map.mp hit
    change a = q at eq'
    subst a
    have same : path = tail := (blank _ member).trans (empty small).symm
    subst path
    exact Bool.false_ne_true ((prior_cost prior tour unique probe cut member).1.symm.trans yes)
  rw [List.map_append,List.map_singleton]
  refine ⟨?_,?_,?_,flow.opened⟩
  · refine List.nodup_append.mpr ⟨single,by simp,?_⟩
    intro a prev b last eq'
    cases List.mem_singleton.mp last
    subst a
    exact novel prev
  · intro x hit
    rcases List.mem_append.mp hit with prev|last
    · exact blank _ prev
    cases List.mem_singleton.mp last
    exact empty small
  intro x hit
  rcases List.mem_append.mp hit with prev|last
  · exact reached _ prev
  cases List.mem_singleton.mp last
  exact seen

end RustM4.HostRules.Allowance
