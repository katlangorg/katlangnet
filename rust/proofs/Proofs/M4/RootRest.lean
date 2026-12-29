import Proofs.M4.RootOther

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

variable (root : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
  (facts : «structure».Facts) (map : overlay.Map)

private theorem holder (id target : graph.Instance) :
    ∀ it x, Preserves root x (exposure.collect.Flow.collect_loop0_loop0_loop0 it x g
      s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
      s.captures s.inferred s.excluded s.indexed s.module_reads facts map id target) := by
  apply exposure.collect.Flow.collect_loop0_loop0_loop0.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map id target
    (motive := fun loop => ∀ it x, Preserves root x (loop it x))
  · frame_admissible
  · intro loop ih it x
    dsimp only
    repeat' first | apply ih | apply expression | port_step

theorem assignments (id : graph.Instance) :
    ∀ it x, Preserves root x (holders it x g s facts map id) := by
  unfold holders
  apply exposure.collect.Flow.collect_loop0_loop0.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map id
    (motive := fun loop => ∀ it x, Preserves root x (loop it x))
  · frame_admissible
  · intro loop ih it x
    dsimp only
    repeat' first | apply ih | apply holder root g s facts map | port_step

theorem others (it : Iter graph.Instance) (x : Flow) (absent : root ∉ it.slice.val.drop it.i) :
    Preserves root x (later it x g s facts map root) := by
  generalize eq : it.slice.val.drop it.i = ids at absent
  induction ids generalizing it x with
  | nil =>
    rw [later,exposure.collect.Flow.collect_loop0,exhausted (it := it) eq]
    simp only [bind_ok,uncurry_apply_pair]
    exact finish x (Stays.self root x)
  | cons id ids ih =>
    obtain ⟨j,next,rest⟩ := more (it := it) (xs := ids) (x := id) eq
    have ne : root ≠ id := by intro h; exact absent (List.mem_cons.mpr (.inl h))
    have no : root ∉ ids := fun h => absent (List.mem_cons_of_mem id h)
    rw [later,exposure.collect.Flow.collect_loop0,next]
    simp only [bind_ok,uncurry_apply_pair]
    refine metered ?_ ?_
    · intro _ _ used; exact Charge.spend used
    intro b m
    cases b with
    | false => exact finish {x with clock := m} (Stays.self root _)
    | true =>
      apply chain (other_body root g s facts map id ne {x with clock := m})
      intro y
      apply skip
      intro
      apply skip
      intro it'
      apply chain (assignments root g s facts map id it' y)
      intro z
      exact ih j z rest no

theorem traverse (head : ∃ rest, s.order.val = root::rest ∧ root ∉ rest)
    (level : ∃ l, s.levels.val[root.val]? = some l ∧ l.ingress = some .Root) :
    Pass g s facts map root where
  head := head
  level := level
  fields x y k n h := (expression root g s facts map x (root,k) n y h).keep
  opens x y h := (opens root g s facts map x root y h).keep
  hidden it x y h := (assignments root g s facts map root it x y h).keep
  outer it x y no h := (others root g s facts map it x no y h).keep

end RustM4.Access.Root
