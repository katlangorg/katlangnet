import Proofs.M4.AllMembers

/-! All physical scopes, including scopes in definitions never read
by the program. Each step completes the next list and leaves the earlier
lists unchanged. Neither the work cursor nor its address can wrap. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {r : lower.Region} {t : Slice U16}
  {tree : raw.Tree} {bound : Nat}

def Before (g h : graph.Graph) (first : Nat) : Prop :=
  ∀ (i : graph.Instance), i.val < first → ∀ a, g.bodies.val[i.val]? = some a →
    ∃ b, h.bodies.val[i.val]? = some b ∧ b.properties.val = a.properties.val

def Assigned (r : lower.Region) (t : Slice U16) (tree : raw.Tree) (h : graph.Graph)
    (first : Nat) (xs : List raw.Scope) : Prop :=
  ∀ (i : Nat) s, xs[i]? = some s → ∀ j : graph.Instance, j.val = first+i →
    OwnerList r t tree h j s

theorem untouchedTail {h : graph.Graph} {i : graph.Instance} {ms n}
    (order : Appends g h i ms) (blank : Blank g i.val (n+1)) :
    Blank h (i.val+1) n := by
  intro j lower upper
  obtain ⟨a,atJ,empty⟩ := blank j (by omega) (by omega)
  obtain ⟨b,seen,eq⟩ := order j a atJ
  have ne : j ≠ i := by rintro rfl;omega
  exact ⟨b,seen,by simp [eq,ne,empty]⟩

theorem preserveBefore {h k : graph.Graph} {i : graph.Instance} {ms}
    (order : Appends g h i ms) (prior : Before h k (i.val+1)) : Before g k i.val := by
  intro j lt a get
  have ne : j ≠ i := by rintro rfl;omega
  obtain ⟨b,found,eq⟩ := order j a get
  obtain ⟨c,read,same⟩ := prior j (by omega) b found
  exact ⟨c,read,by simp [same,eq,ne]⟩

theorem owners_room {left : Nat} {it : Cursor raw.Scope} {xs : List raw.Scope}
    (tail : Rest it.iter xs)
    (valid : ∀ s ∈ xs, ∀ p ∈ s.declarations.val, ValidMember r t tree bound p)
    (within : r.bodies.val + it.count.val + xs.length ≤ bound)
    (inside : bound ≤ g.bodies.val.length) (start : Prepared g (total tree xs + left))
    (blank : Blank g (r.bodies.val+it.count.val) xs.length)
    (fresh : Fresh g (touched r tree xs)) (disjoint : (touched r tree xs).Nodup) :
    ∃ h, declareAt r t tree it g = .ok h ∧ Prepared h left ∧
      Retains g h ∧ Unchanged g h (touched r tree xs) ∧ Before g h (r.bodies.val+it.count.val) ∧
      Assigned r t tree h (r.bodies.val+it.count.val) xs := by
  induction xs generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last tail,bind_ok]
    exact ⟨g,rfl,by simpa [total] using start,Retains.refl _,Unchanged.refl _,
      fun _ _ _ get => ⟨_,get,rfl⟩,by simp [Assigned]⟩
  | cons s xs ih =>
    have limit := inside.trans g.bodies.property
    obtain ⟨k,read,rest,cursor⟩ := RustM4.advance (it := it) tail (by omega)
    rw [List.length_cons] at within blank
    have load : total tree (s::xs) = demand tree s.declarations.val + total tree xs := by simp [total]
    have split' : touched r tree (s::xs) =
        edits r tree s.declarations.val ++ touched r tree xs := by simp [touched]
    rw [load,Nat.add_assoc] at start
    rw [split'] at fresh disjoint ⊢
    obtain ⟨i,get,edge⟩ := body_at r it.count (by unfold Room;omega)
    unfold Edge at edge
    rw [←edge] at blank
    obtain ⟨a,ms,step,added,stored⟩ := ownerList (valid s (by simp)) inside start
      (owner := i) (blank i le_rfl (by omega)) fresh.split.1 (List.nodup_append.mp disjoint).1
    have free := fresh.remaining added.steady disjoint
    have remain := untouchedTail added.order blank
    have next : r.bodies.val + k.count.val = i.val + 1 := by omega
    rw [←next] at remain
    obtain ⟨h,run,final,grow,stable,earlier,done⟩ :=
      ih rest (fun _ m => valid _ (List.mem_cons_of_mem _ m)) (by omega)
        (inside.trans added.grows.length) added.after remain free (List.nodup_append.mp disjoint).2.1
    rw [next] at earlier done
    have kept := stored.later grow (free.classified stable) (earlier i (by omega))
    refine ⟨h,?_,final,added.grows.trans grow,added.steady.trans stable,
      by rw [←edge];exact preserveBefore added.order earlier,?_⟩
    · unfold declareAt at run ⊢
      rw [lower.append_loop5,read,bind_ok]
      simpa [get,step] using run
    · intro n body seen j pos
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at seen
        subst body
        have same : j = i := UScalar.eq_of_val_eq (by omega)
        subst j
        exact kept
      | succ n => exact done n body seen j (by omega)

theorem owners {it : Cursor raw.Scope} {xs : List raw.Scope} (tail : Rest it.iter xs)
    (valid : ∀ s ∈ xs, ∀ p ∈ s.declarations.val, ValidMember r t tree bound p)
    (within : r.bodies.val + it.count.val + xs.length ≤ bound)
    (inside : bound ≤ g.bodies.val.length) (start : Prepared g (total tree xs))
    (blank : Blank g (r.bodies.val+it.count.val) xs.length)
    (fresh : Fresh g (touched r tree xs)) (disjoint : (touched r tree xs).Nodup) :
    ∃ h, declareAt r t tree it g = .ok h ∧ Words.Indexed h.names ∧ Counted h ∧
      Retains g h ∧ Unchanged g h (touched r tree xs) ∧ Before g h (r.bodies.val+it.count.val) ∧
      Assigned r t tree h (r.bodies.val+it.count.val) xs := by
  obtain ⟨h,run,final,kept⟩ :=
    owners_room (left := 0) tail valid within inside start blank fresh disjoint
  exact ⟨h,run,final.indexed,final.counted,kept⟩

end RustM4.Lowering
