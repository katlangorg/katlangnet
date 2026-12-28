import Proofs.M4.Network
import Proofs.M4.Meter
import Proofs.Write

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {d : Network} {i j : Slot} {n : Need} {q : Port}
variable {f : Flow} {xs : List Job} {vs : Vec Need} {k : Usize}

def posted (f : Flow) (i : Slot) (q : Port) (vs : Vec Need) (seen : scope.Index Unit)
    (work : walk.Pending Job) (m : budget.Meter) : Flow :=
  {f with sets := RustM3.write f.sets i {q with needs := vs}, accepted := seen, work, clock := m}

variable {seen : scope.Index Unit} {work : walk.Pending Job} {m : budget.Meter}

private theorem slot (read : f.sets.val[i.val]? = some q) (vs : Vec Need) (j : Slot) :
    (RustM3.write f.sets i {q with needs := vs}).val[j.val]? =
      if j = i then some {q with needs := vs} else f.sets.val[j.val]? := by
  by_cases same : j = i
  · have lt := (List.getElem?_eq_some_iff.mp read).choose
    simp [same,RustM3.write_val,lt]
  · have ne : i.val ≠ j.val := fun h => same (UScalar.eq_of_val_eq h.symm)
    simp [same,RustM3.write_val,ne]

theorem posted_facts (read : f.sets.val[i.val]? = some q) (size : vs.val = q.needs.val ++ [n])
    (j : Slot) (a : Need) :
    Holds (posted f i q vs seen work m).sets.val j a ↔
      Holds f.sets.val j a ∨ j = i ∧ a = n := by
  by_cases same : j = i
  · subst j
    simp [Holds,posted,slot read,read,size]
  · simp [Holds,posted,slot read,same]

theorem post (valid : Routed d) (cur : Current d f xs) (read : f.sets.val[i.val]? = some q)
    (hit : Reaches d i n) (known : Known d.keys n k) (fresh : ¬Holds f.sets.val i n)
    (size : vs.val = q.needs.val ++ [n])
    (index : Aligned seen)
    (added : seen.entries.val = f.accepted.entries.val ++ [()])
    (lookup : ∀ a b x, Entry seen a b x ↔ Entry f.accepted a b x ∨ (a = i ∧ b = k ∧ x = ()))
    (stack : Stack work ((i,n)::xs))
    (clock : m = {f.clock with storage := m.storage})
    (space : m.storage.val = f.clock.storage.val + 2)
    (fit : m.storage.val ≤ m.max_storage.val) :
    Current d (posted f i q vs seen work m) ((i,n)::xs) ∧
        Adds f xs (posted f i q vs seen work m) ((i,n)::xs) := by
  have facts := posted_facts (seen := seen) (work := work) (m := m) read size
  have grow : Adds f xs (posted f i q vs seen work m) ((i,n)::xs) := by
    refine ⟨fun j a h => (facts j a).mpr (.inl h),fun _ _ h => List.mem_cons_of_mem _ h,
      ?_,?_,?_⟩
    · intro j a hold
      rcases (facts j a).mp hold with h|⟨rfl,rfl⟩
      · exact .inl h
      · exact .inr (by simp)
    · change f.clock.work.val ≤ m.work.val
      rw [clock]
    · change f.clock.max_work = m.max_work
      rw [clock]
  refine ⟨⟨⟨cur.links,cur.rows,cur.distinct,cur.keys,index,?_,?_,?_,?_,?_,?_⟩,stack,?_,?_⟩,grow⟩
  · intro j p atJ
    obtain ⟨r,there,filter,readers⟩ := cur.address j p atJ
    by_cases same : j = i
    · subst j
      cases Option.some.inj (there.symm.trans read)
      exact ⟨{q with needs := vs},by simp [posted,slot read],filter,readers⟩
    exact ⟨r,by simp [posted,slot read,same,there],filter,readers⟩
  · intro j r atJ
    simp only [posted,slot read] at atJ
    by_cases same : j = i
    · rw [ite_eq_left same] at atJ
      cases Option.some.inj atJ
      obtain ⟨nd,len⟩ := cur.counts i q read
      have absent := mt (present (n := n) read).mpr fresh
      simp [posted,added,size,List.nodup_append,nd,len]
      rintro x mem rfl
      exact absent mem
    rw [ite_eq_right same] at atJ
    obtain ⟨nd,len⟩ := cur.counts j r atJ
    exact ⟨nd,by simp [posted,added];omega⟩
  · intro j a h key
    rw [facts]
    change Entry seen j h () ↔ _
    have same : h = k ↔ a = n := by
      constructor
      · rintro rfl
        exact valid.distinct a n _ key known
      rintro rfl
      obtain ⟨o,_,table⟩ := indexed cur.keys a.owner a.name
      rw [cur.distinct] at table
      exact Option.some.inj (((table h).mpr key).symm.trans ((table k).mpr known))
    simp [lookup,cur.stored _ _ _ key,same]
  · intro j a h
    rcases (facts j a).mp h with old|⟨rfl,rfl⟩
    · exact cur.sound j a old
    exact hit
  · have := cur.fit
    simp [posted,added,space]
    omega
  · have := cur.fit
    simp [posted,added]
    omega
  · have := cur.length
    simp [posted,space]
    omega
  · intro j a h
    rcases List.mem_cons.mp h with eq|old
    · cases eq
      exact (facts _ _).mpr (.inr ⟨rfl,rfl⟩)
    exact grow.holds _ _ (cur.tasks j a old)

end RustM4.Access
