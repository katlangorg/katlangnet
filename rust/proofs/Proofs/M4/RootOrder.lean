import Relations.M4.Initial

/-! The entry named by the source document is the first body in the
scope order. Reaching it again cannot enlist a second occurrence. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

structure Starts (t : scope.Scopes) (id : graph.Instance) : Prop where
  head : ∃ rest, t.order.val = id::rest ∧ id ∉ rest
  level : ∃ l, t.levels.val[id.val]? = some l ∧ l.ingress = some .Root

variable {g : graph.Graph} {p : prelude.Prelude} {id : graph.Instance}
  {a base math : graph.Algorithm} {s t u : scope.Scopes} {ts us : Jobs}

private theorem first {x : scope.Task} (prior : s.order.val = [])
    (vacant : ∃ l, s.levels.val[id.val]? = some l ∧ l.ingress = none)
    (start : firstTask p id a = x :: ts) (step : Event g p s ts x t us) :
    Starts t id := by
  cases start
  cases step with
  | shared old used =>
    obtain ⟨_,empty,free⟩ := vacant
    cases Option.some.inj (empty.symm.trans old)
    exact (used free).elim
  | openLevel slot _ registered =>
    refine ⟨⟨[],by rw [registered.order,prior];rfl,by simp⟩,?_⟩
    obtain ⟨v,k,cs,_,_,get,_⟩ := registered.placed
    have away : (container s ⟨id,p.owner,.Root,a.parameters⟩).val ≠ id.val :=
      fun h => slot.separate (UScalar.eq_of_val_eq h.symm)
    have lt : id.val < s.levels.val.length := (List.getElem?_eq_some_iff.mp slot.level).choose
    rw [get]
    simp [away,lt,layer]

private theorem next {x : scope.Task} (seen : Starts t id) (step : Event g p t ts x u us) :
    Starts u id := by
  obtain ⟨⟨xs,order,once⟩,l,here,tag⟩ := seen
  cases step with
  | shared | present | last | child => exact ⟨⟨xs,order,once⟩,l,here,tag⟩
  | @occurrence n e b pos _ _ _ _ atOwner _ written =>
    refine ⟨⟨xs,by rw [written.order,order],once⟩,?_⟩
    obtain ⟨v,_,put⟩ := written.levels
    rw [put]
    by_cases eq : pos.owner.val = id.val
    · rw [eq] at atOwner
      cases Option.some.inj (atOwner.symm.trans here)
      have lt := (List.getElem?_eq_some_iff.mp here).choose
      simp [eq,lt,tag]
    · exact ⟨l,by simp [eq,here],tag⟩
  | @openLevel entry _ _ outer _ _ slot _ registered =>
    have ne : entry.body.val ≠ id.val := by
      intro clash
      have read := slot.level
      rw [clash] at read
      have bad := slot.unset
      cases Option.some.inj (read.symm.trans here)
      rw [tag] at bad
      cases bad
    have different : id ≠ entry.body := fun h => ne (congrArg (·.val) h.symm)
    refine ⟨⟨xs ++ [entry.body],by simp [registered.order,order],by simp [once,different]⟩,?_⟩
    obtain ⟨v,k,cs,_,_,get,_⟩ := registered.placed
    rw [get]
    by_cases eq : (container t entry).val = id.val
    · have read := slot.ancestor
      rw [eq] at read
      cases Option.some.inj (read.symm.trans here)
      have lt := (List.getElem?_eq_some_iff.mp here).choose
      simp [eq,lt,tag]
    · exact ⟨l,by simp [eq,ne,here],tag⟩

theorem starts (init : Initial s g p base math) (localId : id ≠ p.owner)
    (user : id ≠ p.math) (stored : g.bodies.val[id.val]? = some a)
    (done : Prefix g p s (firstTask p id a) t []) : Starts t id := by
  obtain ⟨l,v,w,_,_,unset,_,_,levels⟩ := init.levels
  have fresh : ∃ b, s.levels.val[id.val]? = some b ∧ b.ingress = none := by
    have x : p.owner.val ≠ id.val := fun eq => localId (UScalar.eq_of_val_eq eq.symm)
    have y : p.math.val ≠ id.val := fun eq => user (UScalar.eq_of_val_eq eq.symm)
    have lt := (List.getElem?_eq_some_iff.mp stored).choose
    exact ⟨l,by simp [levels,x,y,lt],unset⟩
  suffices ∀ z ys, Prefix g p s (firstTask p id a) z ys →
      (s = z ∧ firstTask p id a = ys) ∨ Starts z id by
    exact (this _ _ done).resolve_left (by simp [firstTask])
  intro z ys trace
  induction trace with
  | refl => exact .inl ⟨rfl,rfl⟩
  | next _ step ih =>
    right
    rcases ih with ⟨rfl,head⟩|seen
    · exact first init.order fresh head step
    · exact next seen step

end RustM4.Ownership
