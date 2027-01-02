import Proofs.M4.Applied
import Proofs.M4.Register

/-! One missing name and no storage left. The install loop returns the
table unchanged with a storage failure, so the former statement that it
always installs every name fails. All other premises hold: the cursor is
ready, the table is aligned and there is physical room. The corrected
statement gives the empty prefix. -/

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership

theorem single_unpaid :
    ∃ (g : graph.Graph) (c : walk.PatternWalk) (p : graph.Pattern) (r : rewrite.Rewrites)
      (m u : budget.Meter),
      Patterns.Ready g c [p] ∧ Aligned r.lifted ∧
      r.lifted.entries.val.length + [p].length ≤ Usize.max ∧
      m.failure = none ∧ m.max_storage = 0#usize ∧
      rewrite.Rewrites.install_loop g r 0#usize m c = .ok (r,u) ∧
      u.failure = some (.Storage 0#usize) ∧
      ¬ Extends 0#usize [p] r r := by
  let b : graph.Capture := ⟨.New,none,0#usize,.Normal,none,false,0#usize⟩
  let p : graph.Pattern := ⟨.Bind b,none,none⟩
  obtain ⟨v,_,one⟩ := RustM2.push (alloc.vec.Vec.new _) p
    (by simp; have := RustM2.room; omega)
  obtain ⟨vs,_,lists⟩ := RustM2.push (alloc.vec.Vec.new _) v
    (by simp; have := RustM2.room; omega)
  let g : graph.Graph := ⟨alloc.vec.Vec.new _,0#usize,⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,vs,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  have slot : g.patterns.val[(0#usize).val]? = some v := by simp [g,lists]
  have expanded : Patterns.Expansion g v.val [p] := by
    simp only [one]
    exact .node (children := []) (below := []) (rest := []) rfl .empty .empty
  obtain ⟨c,_,ready⟩ := Patterns.start slot expanded
  obtain ⟨d,get,next⟩ := Patterns.advance ready
  obtain ⟨_,finish,_⟩ := Patterns.advance next
  obtain ⟨table,_,aligned,nil,absent⟩ := Ownership.empty rewrite.Source
  obtain ⟨prior,_⟩ := Applied.start
  let r := {prior with lifted := table}
  let m : budget.Meter :=
    ⟨0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,none,none⟩
  let u := {m with failure := some (budget.Stop.Storage 0#usize)}
  have low : 1#usize > core.num.Usize.saturating_sub m.max_storage m.storage := by
    simp [m,UScalar.lt_equiv,RustM3.sub_val]
  have debit : budget.Meter.allocate m 1#usize = .ok (false,u) := by
    simp only [budget.Meter.allocate,lift,bind_ok,ite_eq_left low]
    simp [m,u,budget.Meter.stop,core.option.Option.is_none]
  have miss : scope.Index.get r.lifted 0#usize b.name = .ok none :=
    searchable aligned _ _ _ (absent _ _)
  refine ⟨g,c,p,r,m,u,ready,aligned,?_,rfl,rfl,?_,rfl,?_⟩
  · simp [r,nil]; have := RustM2.room; omega
  · rw [rewrite.Rewrites.install_loop,get]
    simp only [List.head?_cons,bind_ok]
    change walk.PatternWalk.next d g = .ok (none,_) at finish
    change (scope.Index.get r.lifted 0#usize 0#usize = .ok none) at miss
    simp only [p,b,miss,core.option.Option.is_none,Option.isNone_none,↓reduceIte,
      debit,uncurry_apply_pair,Bool.false_eq_true,bind_ok]
    rw [rewrite.Rewrites.install_loop,finish]
    simp only [bind_ok,uncurry_apply_pair]
  · intro all
    have old := absent 0#usize b.name
    have new := all.2 0#usize b.name none old
    have present : installed 0#usize 0#usize b.name none [p] = some ⟨0#usize,b.mode⟩ := by
      simp [installed,matchesAt,p]
    have impossible := (old _).mpr ((new _).mp present)
    cases impossible

/-- The corrected statement holds on this run. -/
theorem unpaid_prefix :
    ∃ (r : rewrite.Rewrites) (p : graph.Pattern) (m u : budget.Meter),
      Installation 0#usize [p] r m r u ∧ remaining m < missingNames (presentAt 0#usize r) [p] ∧
      u.failure = some (.Storage 0#usize) ∧ ¬ Extends 0#usize [p] r r := by
  obtain ⟨g,c,p,r,m,u,ready,table,room,_,_,run,fail,short⟩ := single_unpaid
  obtain ⟨v,z,again,h⟩ := install_all ready table room 0#usize m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (again.symm.trans run))
  exact ⟨_,_,_,_,h,lt_of_not_ge (fun fit => short (h.complete fit).extendsTable),fail,short⟩

theorem former_install_fails : ¬ ∀ {g : graph.Graph} {c : walk.PatternWalk} {ps : List graph.Pattern}
    {r : rewrite.Rewrites}, Patterns.Ready g c ps → Aligned r.lifted →
    r.lifted.entries.val.length + ps.length ≤ Usize.max → ∀ (id : graph.Instance) (m : budget.Meter),
    ∃ u z, rewrite.Rewrites.install_loop g r id m c = .ok (u,z) ∧ Aligned u.lifted ∧
      Extends id ps r u := by
  intro claimed
  obtain ⟨_,_,_,_,m,_,ready,table,room,_,_,run,_,short⟩ := single_unpaid
  obtain ⟨_,_,again,_,all⟩ := claimed ready table room 0#usize m
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective (again.symm.trans run))
  exact short all

end RustM4.Forwarding
