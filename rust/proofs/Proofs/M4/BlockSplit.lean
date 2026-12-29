import Proofs.M4.BlockClaims

/-! Splitting the work stack separates all the addresses that its
topmost callback can return from those kept by the remaining work. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

theorem pool_cons : pool a (x :: xs) = waiting a x ++ pool a xs := by
  simp [pool]

theorem slots_cons : slots a (x :: xs) = reserved a x ++ slots a xs := rfl

theorem Sound.tail (ok : Sound a (x :: xs)) : Sound a xs := by
  obtain ⟨unique,inside,disjoint,stored,opens⟩ := ok
  rw [pool_cons] at unique inside
  rw [slots_cons] at disjoint stored opens
  exact ⟨(List.nodup_append.mp unique).2.1,fun k m => inside k (List.mem_append_right _ m),
    (List.nodup_append.mp disjoint).2.1,fun k m => stored k (List.mem_append_right _ m),
    fun v h => ⟨(opens v h).1,fun m => (opens v h).2 (List.mem_append_right _ m)⟩⟩

theorem Sound.release (ok : Sound a (x :: xs)) (held : j ∈ waiting a x) : Free a xs j := by
  have one := ok.unique
  have bounds := ok.inside
  rw [pool_cons] at one bounds
  exact ⟨bounds j (List.mem_append_left _ held),
    fun mem => (List.nodup_append.mp one).2.2 _ held _ mem rfl⟩

theorem Sound.indices (ok : Sound a xs) (present : i ∈ slots a xs) :
    i < a.bundles.val.length := by
  obtain ⟨_,read,_⟩ := ok.stored _ present
  exact (List.getElem?_eq_some_iff.mp read).choose

theorem Sound.pending (ok : Sound a xs) (held : x ∈ xs) (own : i ∈ future x) :
    i < a.bodies.val.length :=
  ok.inside _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨x,held,List.mem_append_left _ own⟩))

theorem Sound.fresh (ok : Sound a xs) (lt : a.bodies.val.length ≤ i) :
    i ∉ pool a xs := fun mem => Nat.not_lt_of_ge lt (ok.inside _ mem)

theorem Sound.passive (ok : Sound a xs) (noBody : future x = []) (noRows : reserved a x = []) :
    Sound a (x :: xs) := by
  have eq : pool a (x :: xs) = pool a xs := by simp [pool_cons,waiting,noBody,noRows]
  have same : slots a (x :: xs) = slots a xs := by simp [slots_cons,noRows]
  constructor
  · rw [eq];exact ok.unique
  · rw [eq];exact ok.inside
  · rw [same];exact ok.disjoint
  · rw [same];exact ok.stored
  rw [same];exact ok.opens

theorem Available.move (h : Available a xs n)
    (read : ∀ (k : Nat) e, a.nodes.val[k]? = some e → b.nodes.val[k]? = some e)
    (keep : ∀ i, Free a xs i → Free b ys i) : Available b ys n := by
  induction h with
  | node hit bare _ ih => exact .node (read _ _ hit) (fun i eq => keep _ (bare i eq)) ih

theorem Available.bound (h : Available a xs n) : n.val < a.nodes.val.length := by
  cases h with
  | node hit _ _ => exact (List.getElem?_eq_some_iff.mp hit).choose

theorem Available.direct_free (h : Available a xs n) (mem : i ∈ direct a n) :
    Free a xs i := by
  cases h with
  | @node _ e hit bare _ =>
    cases eq : e.form <;> simp [direct,hit,eq,block] at mem
    subst i
    exact bare _ eq

theorem Available.simple (h : Available a xs n) : (direct a n).Nodup := by
  cases h with
  | @node _ e hit _ _ =>
    cases eq : e.form <;> simp [direct,hit,eq,block]

end RustM4.ParserRoom.Blocks
