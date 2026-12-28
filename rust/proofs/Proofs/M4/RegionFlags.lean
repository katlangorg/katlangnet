import Proofs.M4.PublishMembers

/-! A flag belongs to the property at the same ordinal. When there are
deferred regions, it depends on the declaring owner, independently of
the target, its spelling and the reader. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {e : exposure.Exposure}

def Flag (s : scope.Scopes) (p : graph.Property) (b : Bool) : Prop :=
  ∃ l, s.levels.val[p.owner.val]? = some l ∧ b = (l.region != 0#usize)

def Flags (s : scope.Scopes) (g : graph.Graph) (e : exposure.Exposure) : Prop :=
  if s.regions.val = [] then e.provisional.val = []
  else List.Forall₂ (Flag s) g.members.val e.provisional.val

def mark (it : Iter graph.Property) (s : scope.Scopes) :=
  exposure.provisional_loop it s

theorem flag_loop {it : Iter graph.Property} {ps : List graph.Property} {v z : Vec Bool}
    (tail : Rest it ps) (space : v.val.length + ps.length ≤ Usize.max)
    (run : mark it s v = .ok z) :
    ∃ ys, z.val = v.val ++ ys ∧ List.Forall₂ (Flag s) ps ys := by
  induction ps generalizing it v with
  | nil =>
    rw [mark,exposure.provisional_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [mark,exposure.provisional_loop,get,bind_ok] at run
    simp only [scope.Scopes.level,fetch,deref_val,bind_ok] at run
    cases hit : s.levels.val[p.owner.val]? with
    | none => simp [hit] at run
    | some l =>
      simp [hit] at run
      obtain ⟨w,add,run⟩ := returned run
      simp only [List.length_cons] at space
      have done := pushed (by omega) add
      obtain ⟨ys,out,all⟩ := ih (v := w) rest (by simp [done];omega) run
      exact ⟨_::ys,by simp [out,done],.cons ⟨l,hit,rfl⟩ all⟩

theorem flags_empty (s : scope.Scopes) (b : Bool)
    (test : alloc.vec.Vec.is_empty s.regions = .ok b) :
    b = true ↔ s.regions.val = [] := by
  simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length] at test
  subst b
  simp

theorem requirements (e : exposure.Exposure) (m : graph.Member) :
    exposure.Exposure.requirements e m =
      .ok (if e.complete ∧ e.provisional.val[m.val]? ≠ some true
           then e.members.val[m.val]? else none) := by
  cases h : e.complete
  · simp [exposure.Exposure.requirements,h]
  cases hit : e.provisional.val[m.val]? with
  | none => simp [exposure.Exposure.requirements,h,exposure.Exposure.pending,fetch,hit]
  | some b =>
    cases b <;> simp [exposure.Exposure.requirements,h,exposure.Exposure.pending,fetch,hit]

end RustM4.Access
