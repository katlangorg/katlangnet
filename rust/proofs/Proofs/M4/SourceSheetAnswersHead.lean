import Proofs.M4.SourceSheetAnswersEarlier
import Proofs.M4.SourceSheetAnswersSites
import Proofs.M4.SourceScheduledSettlementSeats

/-! The root has a positive serial and there are no earlier bodies. Its
first scheduling therefore appends it to the empty queue. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Configured.SourceAnswering (next_rest level_iff)
open katlang_kernel.«structure».solve

variable {o : Opening} {s : scope.Scopes} {q w : Queue}

def Head (q : Queue) := q.entries.val[q.cursor.val]? = some 0#usize

private theorem placed (o : Opening) : ∃ k, scope.Scopes.place o.s.scopes 0#usize = .ok (some k) ∧
    k.val < o.s.scopes.order.val.length := by
  obtain ⟨l,get,_⟩ := o.order.1.root
  have pos := (level (by simp [o.order.1.order]) get).1
  have high : l.serial > o.s.scopes.earlier := by
    rw [build_earlier o.start.fields.scope]
    exact Nat.pos_of_ne_zero pos
  have place : ∃ k, scope.Scopes.place o.s.scopes 0#usize = .ok (some k) := by
    simp only [scope.Scopes.place,level_iff.mpr get,bind_ok,high,↓reduceIte,lift]
    exact ⟨_,rfl⟩
  obtain ⟨k,hit⟩ := place
  have located := Configured.SourceScheduledSettlement.build_seats o.start.fields.scope _ _
    (List.getElem?_eq_some_iff.mp (way o).body).1 hit
  exact ⟨_,hit,(List.getElem?_eq_some_iff.mp located).1⟩

private theorem blanks : ∀ it (rows : alloc.vec.Vec (alloc.vec.Vec graph.Instance))
    (flags : alloc.vec.Vec Bool), ∀ xs, Rest it xs → rows.val.length = flags.val.length →
      (∀ x ∈ flags.val, x = false) →
      Returns (fun p => p.1.val.length = rows.val.length + xs.length ∧
        p.2.val.length = rows.val.length + xs.length ∧ ∀ x ∈ p.2.val, x = false)
        (Queue.new_loop0 it rows flags) := by
  apply Queue.new_loop0.fixpoint_induct
    (motive := fun loop => ∀ it (rows : alloc.vec.Vec (alloc.vec.Vec graph.Instance))
      (flags : alloc.vec.Vec Bool), ∀ xs, Rest it xs → rows.val.length = flags.val.length →
        (∀ x ∈ flags.val, x = false) →
        Returns (fun p => p.1.val.length = rows.val.length + xs.length ∧
          p.2.val.length = rows.val.length + xs.length ∧ ∀ x ∈ p.2.val, x = false)
          (loop it rows flags))
  · frame_admissible
  intro loop ih it rows flags xs rest size clear p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨by simp,by simp [size],clear⟩
  subst some_ eq
  obtain ⟨r1,one,run⟩ := returned run
  obtain ⟨f1,two,run⟩ := returned run
  have e1 := appended one
  have e2 := appended two
  obtain ⟨x,y,z⟩ := ih j r1 f1 ys later (by simp [e1,e2,size]) (by
    intro x hit
    rw [e2,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact clear x hit
    · rfl) p run
  refine ⟨?_,?_,z⟩
  · rw [x,e1]
    simp
    omega
  · rw [y,e1]
    simp
    omega

private theorem slot {α : Type} (v : alloc.vec.Vec α) (k : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice k =
      .ok (v.val[k.val]?,v.slice.set_opt k) := RustM3.update _ _

private theorem keep {i} (h : Head q) (run : Queue.schedule q s i = .ok w) : Head w := by
  unfold Queue.schedule at run
  obtain ⟨p,_,run⟩ := returned run
  cases p
  · cases Result.ok_injective run; exact h
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run; exact h
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  unfold Head
  simp only [appended push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

private theorem later (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it q, Head q → Returns Head (Queue.new_loop1 it v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 q) := by
  apply Queue.new_loop1.fixpoint_induct v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it q, Head q → Returns Head (loop it q))
  · frame_admissible
  intro loop ih it q h w run
  dsimp only at run
  obtain ⟨⟨a,j⟩,_,run⟩ := returned run
  cases a
  · cases Result.ok_injective run; exact h
  obtain ⟨_,step,run⟩ := returned run
  exact ih j _ (keep h step) _ run

theorem head (run : Queue.new o.s.scopes = .ok q) : Head q := by
  obtain ⟨k,hit,lt⟩ := placed o
  have rest : Rest ⟨alloc.vec.Vec.deref o.s.scopes.order,0⟩ o.s.scopes.order.val :=
    by simpa using rest_start (alloc.vec.Vec.deref o.s.scopes.order)
  rw [Queue.new] at run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  obtain ⟨⟨rows,flags⟩,first,run⟩ := returned run
  obtain ⟨_,size,clear⟩ := blanks _ _ _ _ rest rfl
    (fun _ mem => absurd mem List.not_mem_nil) _ first
  have low : k.val < flags.val.length := by rw [size]; omega
  have read : flags.val[k.val]? = some false :=
    (List.getElem?_eq_getElem low).trans (congrArg some (clear _ (List.getElem_mem low)))
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  rw [Queue.new_loop1] at run
  obtain ⟨⟨v,j⟩,next,run⟩ := returned run
  rw [o.order.1.order] at rest
  rcases next_rest rest next with ⟨_,bad⟩ | ⟨a,ys,rfl,eq,_⟩
  · cases bad
  cases eq
  obtain ⟨z,offer,run⟩ := returned run
  refine later _ _ _ _ _ _ _ _ _ _ _ _ _ j z ?_ _ run
  change Queue.schedule ⟨alloc.vec.Vec.new _,flags,0#usize,rows,t⟩ o.s.scopes 0#usize = .ok z at offer
  simp only [Queue.schedule,hit,bind_ok,lift,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair,
    read,Bool.false_eq_true,↓reduceIte] at offer
  obtain ⟨_,push,offer⟩ := returned offer
  cases Result.ok_injective offer
  simp [Head,appended push]

theorem Head.next {a} (h : Head q) (run : Queue.next q s = .ok (a,w)) : a = some 0#usize := by
  unfold Head at h
  simp only [Queue.next,fetch,deref_val,h,bind_ok,lift] at run
  obtain ⟨p,_,run⟩ := returned run
  cases p
  · exact (Prod.mk.inj (Result.ok_injective run)).1.symm
  simp only [bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair] at run
  split at run <;> exact (Prod.mk.inj (Result.ok_injective run)).1.symm

end RustM4.Sheet.SourceSheetAnswers
