import Proofs.M4.SourceFinalSurveyQueries

/-! Publishing a lifted answer checks its shape against the selected
one. Invert that comparison on the successful path. A walk of the first
list determines a walk of exactly the same length on the second list,
including the case where a shared sublist skips the comparison. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel RustM2

private abbrev Pair := graph.Patterns × graph.Patterns × Usize

variable {g : graph.Graph} {p q : graph.Pattern} {l r : graph.Patterns}

private theorem items {s : Slice graph.Pattern} (run : graph.Graph.items g l = .ok s) :
    ∃ v, g.patterns.val[l.val]? = some v ∧ v.val = s.val := by
  unfold graph.Graph.items at run
  simp only [deref_val,fetch,bind_ok] at run
  cases hit : g.patterns.val[l.val]? with
  | none => rw [hit] at run; simp at run
  | some v =>
    rw [hit] at run
    cases Result.ok_injective run
    exact ⟨v,rfl,(Slice.from_val _ _).symm⟩

private theorem matching {z w : walk.Pending Pair} {fs : List Pair}
    (pending : Stack z fs) (room : fs.length < Usize.max)
    (same : signature.shapes.same_pattern p q z = .ok (true,w)) :
    (Patterns.child p = none ∧ Patterns.child q = none ∧ Stack w fs) ∨
    ∃ x y, Patterns.child p = some x ∧ Patterns.child q = some y ∧
      Stack w ((x,y,0#usize)::fs) := by
  unfold signature.shapes.same_pattern at same
  cases one : p.kind <;> cases two : q.kind <;> rw [one,two] at same <;>
    dsimp only at same <;> try exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective same)).1).elim
  case Bind.Bind =>
    split at same
    · obtain ⟨_,_,same⟩ := returned same
      cases Result.ok_injective same
      exact .inl ⟨by simp [Patterns.child,one],by simp [Patterns.child,two],pending⟩
    cases Result.ok_injective same
  case Number.Number =>
    obtain ⟨_,_,same⟩ := returned same
    cases Result.ok_injective same
    exact .inl ⟨by simp [Patterns.child,one],by simp [Patterns.child,two],pending⟩
  all_goals
    first
    | (cases (Prod.mk.inj (Result.ok_injective same)).2; exact .inl ⟨by simp [Patterns.child,one],by simp [Patterns.child,two],pending⟩)
    | (obtain ⟨_,push,same⟩ := returned same
       cases Result.ok_injective same
       have step : ∀ {w} {t : Pair}, walk.Pending.push z t = .ok w → Stack w (t::fs) := by
         intro w t step
         obtain ⟨_,again,next⟩ := pending.push t room
         cases Result.ok_injective (step.symm.trans again)
         exact next
       have next := step push
       exact .inr ⟨_,_,by simp [Patterns.child,one],by simp [Patterns.child,two],next⟩)

private theorem compared (g : graph.Graph) : ∀ (size : Nat) (x y : graph.Patterns) (i : Usize)
    (s : walk.Pending Pair) (fs : List Pair) (v : alloc.vec.Vec graph.Pattern) (xs : List graph.Pattern),
    xs.length = size → xs.length + fs.length < Usize.max → g.patterns.val[x.val]? = some v →
    Patterns.Expansion g (v.val.drop i.val) xs → Stack s ((x,y,i)::fs) →
    signature.shapes.same_loop s g = .ok true →
    (∃ w ys, g.patterns.val[y.val]? = some w ∧ Patterns.Expansion g (w.val.drop i.val) ys ∧
      ys.length = xs.length) ∧
    ∃ t, Stack t fs ∧ signature.shapes.same_loop t g = .ok true := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
  intro x y i s fs v xs num room read walk work run
  obtain ⟨z,pop,left⟩ := work.pop
  rw [signature.shapes.same_loop.eq_def,pop,bind_ok] at run
  simp only [uncurry_apply_pair] at run
  split at run
  swap
  · rename_i eq
    have same : x = y := by apply eqval.mpr; simpa using eq
    exact ⟨⟨_,_,same ▸ read,walk,rfl⟩,z,left,run⟩
  obtain ⟨a,first,run⟩ := returned run
  obtain ⟨b,second,run⟩ := returned run
  obtain ⟨_,get,one⟩ := items first
  cases Option.some.inj (get.symm.trans read)
  obtain ⟨w,hit,two⟩ := items second
  split at run
  · cases Result.ok_injective run
  rename_i eq
  have same : v.val.length = w.val.length := by
    rw [one,two]
    simpa using eq
  rw [fetch,← one,bind_ok] at run
  by_cases low : i.val < v.val.length
  swap
  · have high := Nat.le_of_not_gt low
    rw [List.getElem?_eq_none high] at run
    rw [List.drop_eq_nil_of_le high] at walk
    cases walk
    exact ⟨⟨_,[],hit,by rw [List.drop_eq_nil_of_le (same ▸ high)]; exact .empty,rfl⟩,z,left,run⟩
  have low' := low
  rw [same] at low'
  rw [List.getElem?_eq_getElem low] at run
  simp only [fetch,← two,List.getElem?_eq_getElem low',bind_ok,lift] at run
  rw [List.drop_eq_getElem_cons low] at walk
  cases walk with
  | @node _ _ inner below after down deep across =>
  simp only [List.length_cons,List.length_append] at num room
  let j := core.num.Usize.saturating_add i 1#usize
  have succ : j.val = i.val + 1 := RustM3.Layout.inc_val i (by have := v.property; omega)
  obtain ⟨z1,push,back⟩ := left.push (x,y,j) (by omega)
  rw [push,bind_ok] at run
  obtain ⟨⟨flag,z2⟩,matched,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i yes
  subst flag
  obtain ⟨children,ys,contents,nested,len,t,stack,next⟩ :
      ∃ children ys, Patterns.Contents g (Patterns.child w.val[i.val]) children ∧
        Patterns.Expansion g children ys ∧ ys.length = below.length ∧
        ∃ t, Stack t ((x,y,j)::fs) ∧ signature.shapes.same_loop t g = .ok true := by
    rcases matching back (by simp only [List.length_cons]; omega) matched with
      ⟨lp,rp,same⟩ | ⟨a,b,lp,rp,more⟩
    · rw [lp] at down
      change inner = [] at down
      subst inner
      cases deep
      exact ⟨[],[],by rw [rp]; rfl,.empty,rfl,_,same,run⟩
    rw [lp] at down
    obtain ⟨u,stored,rfl⟩ := down
    obtain ⟨⟨d,ys,getD,deep',sz⟩,tail⟩ :=
      ih below.length (by omega) a b 0#usize _ _ _ below rfl
        (by simp only [List.length_cons]; omega) stored (by simpa using deep) more run
    exact ⟨d.val,ys,by rw [rp]; exact ⟨d,getD,rfl⟩,by simpa using deep',sz,tail⟩
  obtain ⟨⟨u,zs,getU,across',len'⟩,tail⟩ := ih after.length (by omega) x y j t fs _ after rfl
    (by omega) read (by rw [succ]; exact across) stack next
  cases Option.some.inj (getU.symm.trans hit)
  rw [succ] at across'
  refine ⟨⟨_,w.val[i.val] :: (ys ++ zs),hit,?_,by simp [len,len']⟩,tail⟩
  rw [List.drop_eq_getElem_cons low']
  exact .node contents nested across'

theorem same_group {a b : signature.Answer} {xs} (old : Roles.Group g a.patterns xs)
    (same : signature.shapes.same g a b = .ok true) :
    ∃ ys, Roles.Group g b.patterns ys ∧ ys.length = xs.length := by
  unfold signature.shapes.same at same
  obtain ⟨_,_,same⟩ := returned same
  split at same
  swap
  · cases Result.ok_injective same
  obtain ⟨z,start,empty⟩ := Stack.fresh Pair
  have room := old.bound
  obtain ⟨s,push,one⟩ := empty.push (a.patterns,b.patterns,0#usize) (by simp only [List.length_nil]; omega)
  rw [start,bind_ok,push,bind_ok] at same
  obtain ⟨v,read,walk⟩ := old.located
  obtain ⟨⟨w,ys,hit,path,len⟩,_⟩ := compared g _ _ _ _ _ _ _ xs rfl (by simpa using room)
    read (by simpa using walk) one same
  exact ⟨ys,⟨⟨w,hit,by simpa using path⟩,by omega⟩,len⟩

end RustM4.Configured.SourceFinalSurvey
