import Proofs.M4.WiringLists
import Proofs.M4.PatternSlotReached
import Proofs.M4.AbsentLowered

/-! The leading signature is empty. The next interval has every
pattern of the document in order, at the registered position of
its own list. A nested group uses the same translated offset. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

open ParserRoom SourceImage
open RustM4.Heads (Placed Corresponds)

variable {words : graph.Names} {t : Slice U16} {d : raw.Document} {id : graph.Patterns}
  {p : raw.Pattern} {q : graph.Pattern} {n pos : Nat}

private theorem item {entry}
    (order : Corresponds r t d words entry p q)
    (raw : PatternSlots.Nested d.tree.patterns.val.length p)
    (space : r.patterns.val + d.tree.patterns.val.length ≤ n) : EdgeAt n q := by
  cases p <;> simp only [Corresponds] at order
  case Bind => obtain ⟨_,_,rfl⟩ := order;exact trivial
  case Hole => obtain ⟨_,_,rfl⟩ := order;exact trivial
  case Text => obtain ⟨_,_,rfl⟩ := order;exact trivial
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := order;exact trivial
  case Boolean => subst q;exact trivial
  case Sequence i _ | List i _ =>
    obtain ⟨j,eq,rfl⟩ := order
    change j.val < n
    rw [eq]
    exact (Nat.add_lt_add_left (show i.val < _ from raw) _).trans_le space

private theorem list {xs ys}
    (paired : Placed r t d words id pos xs ys)
    (valid : ∀ p ∈ xs, PatternSlots.Nested d.tree.patterns.val.length p)
    (space : r.patterns.val + d.tree.patterns.val.length ≤ n) :
    ∀ q ∈ ys, EdgeAt n q := by
  induction paired with
  | nil => simp
  | cons _ first _ ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp valid
    exact List.forall_mem_cons.mpr ⟨item first head space,ih rest⟩

theorem initial_lists {cap profile} (empty : graph.Graph.empty = .ok g)
    (read : parser.parse t cap profile = .ok d) (old : Existing g h)
    (rows : Rebased (baseOf 0#usize g) t d h) (sizes : Sizes g h d.tree) : Nested h := by
  have off := offsets empty
  intro xs mem
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
  have low := (List.getElem?_eq_some_iff.mp get).choose
  rw [sizes.patterns,off.patterns] at low
  cases k with
  | zero =>
    obtain ⟨_,init,_,_,_,_,_,_,table⟩ := Lowering.start
    cases Result.ok_injective (empty.symm.trans init)
    obtain ⟨v,hit,_⟩ := (Reserved.empty empty).signature
    have blank : v.val = [] := by
      have mem : v.val ∈ g.patterns.val.map (·.val) :=
        List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,rfl⟩
      rwa [table,List.mem_singleton] at mem
    cases Option.some.inj (get.symm.trans (old.heads _ _ hit))
    intro p seen
    rw [blank] at seen
    cases seen
  | succ k =>
    have inside : k < d.tree.patterns.val.length := by omega
    obtain ⟨_,_,pos,stored,paired⟩ := rows.heads k _ (List.getElem?_eq_getElem inside)
    change _ = g.patterns.val.length + k at pos
    rw [pos,off.patterns,Nat.add_comm] at stored
    cases Option.some.inj (stored.symm.trans get)
    exact list paired ((PatternSlots.parsed read).nested _ (List.getElem_mem inside))
      (by rw [sizes.patterns];exact le_rfl)

end RustM4.Configured.Absent.Wiring
