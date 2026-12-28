import Proofs.M4.Numbering

/-! A new seed changes the initial reachability relation but neither
the permitted transfers nor the interpretation of earlier keys. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {f : Flow} {xs : List Job} {paths : Site}
variable {i : Slot} {q : Port} {n : Need} {k : Usize} {vs : Vec Need}
variable {seen : scope.Index Unit} {work : walk.Pending Job} {m : budget.Meter}

theorem retarget (h : Numbered f paths xs) (read : f.sets.val[i.val]? = some q)
    (size : vs.val = q.needs.val ++ [n]) (known : Known f.distinct n k) :
    let d := graphAt (posted f i q vs seen work m) paths
    Routed d ∧ Current d f xs ∧ Reaches d i n := by
  intro d
  have before (j : Slot) (p : Port) (get : d.ports[j.val]? = some p) :
      ∃ r, f.sets.val[j.val]? = some r ∧ r.filter = p.filter ∧ r.readers = p.readers := by
    change (posted f i q vs seen work m).sets.val[j.val]? = some p at get
    by_cases same : j = i
    · subst j
      have inside := (List.getElem?_eq_some_iff.mp read).choose
      simp [posted,RustM3.write_val,inside] at get
      subst p
      exact ⟨q,read,rfl,rfl⟩
    have ne : i.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq.symm)
    simp [posted,RustM3.write_val,ne] at get
    exact ⟨p,get,rfl,rfl⟩
  have len : d.ports.length = f.sets.val.length := by simp [d,graphAt,posted,RustM3.write_val]
  have holds : ∀ j a, Holds d.ports j a ↔ Holds f.sets.val j a ∨ j = i ∧ a = n :=
    posted_facts read size
  have sound (j : Slot) (a : Need) (held : Holds f.sets.val j a) : Reaches d j a :=
    .seed ((holds j a).mpr (.inl held))
  have cur := h.progress
  refine ⟨⟨h.route.ancestry,?_,?_,?_,?_,h.route.distinct⟩,
    ⟨⟨rfl,rfl,rfl,cur.keys,cur.index,before,cur.counts,cur.stored,sound,cur.fit,
      cur.storage⟩,cur.stack,cur.length,cur.tasks⟩,
      .seed ((holds i n).mpr (.inr ⟨rfl,rfl⟩))⟩
  · intro j row
    rw [len]
    exact h.route.captured j row
  · intro j p atJ
    obtain ⟨r,old,eq,_⟩ := before j p atJ
    rw [←eq]
    exact h.route.filters j r old
  · rintro a b ⟨p,atP,mem⟩
    obtain ⟨r,old,_,same⟩ := before a p atP
    rw [len]
    exact h.route.readers a b ⟨r,old,by rwa [same]⟩
  intro j a hold
  rcases (holds j a).mp hold with old|⟨rfl,rfl⟩
  · exact h.route.keysOf _ _ old
  exact ⟨_,known⟩

end RustM4.Access
