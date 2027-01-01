import Proofs.M4.SourceChoosingWeights

/-! The single steps of a composition: which names and groups are left,
what closing a group gives, and how a stored list grows. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- The keys of `U` that the table has not met are in `ws`. Both together
are at most `k`. -/
structure Pool (U : Nat → Prop) (t : scope.Index Unit) (ws : List Nat) (k : Nat) : Prop where
  table : Aligned t
  left : ∀ x : Usize, U x.val → (∃ v, Entry t x 0#usize v) ∨ x.val ∈ ws
  room : t.entries.val.length + ws.length ≤ k

theorem Pool.insert {U : Nat → Prop} {t : scope.Index Unit} {ws : List Nat} {k : Nat} (p : Pool U t ws k)
    (room : k < Usize.max) {x : Usize} (known : U x.val) :
    scope.Index.insert t x 0#usize () ⦃ fresh u =>
      if fresh = true then x.val ∈ ws ∧ Pool U u (ws.erase x.val) k else Pool U u ws k ⦄ := by
  have space := p.room
  obtain ⟨fresh,u,run,ok,new,change⟩ := Ownership.insert p.table x 0#usize () (by omega)
  refine returns run ?_
  cases fresh
  · have same : u = t := change
    subst same
    simpa using p
  · obtain ⟨grown,entries⟩ := change
    have mem : x.val ∈ ws := (p.left x known).resolve_left (new.mp rfl)
    have size := List.length_erase_of_mem mem
    have some := List.length_pos_of_mem mem
    refine ⟨mem,ok,fun z hz => ?_,by rw [grown]; simp only [List.length_append,List.length_singleton]; omega⟩
    by_cases eq : z.val = x.val
    · exact .inl ⟨(),(entries ..).mpr (.inr ⟨UScalar.eq_of_val_eq eq,rfl,rfl⟩)⟩
    · rcases p.left z hz with ⟨v,old⟩ | old
      · exact .inl ⟨v,(entries ..).mpr (.inl old)⟩
      · exact .inr ((List.mem_erase_of_ne eq).mpr old)

theorem Pool.fresh (U : Nat → Prop) (ws : List Nat) (all : ∀ x, U x → x ∈ ws) :
    scope.Index.new Unit ⦃ t => Pool U t ws ws.length ⦄ := by
  obtain ⟨t,run,ok,empty,_⟩ := Ownership.empty Unit
  exact returns run ⟨ok,fun x h => .inr (all _ h),by simp [empty]⟩

variable {g h k a b : graph.Graph} {o u : Nat → Prop} {ps qs : List graph.Pattern} {m n M N : Nat}
  {p q : graph.Pattern} {c d : graph.Patterns} {v w : alloc.vec.Vec graph.Pattern} {ns : List Nat}

theorem child_run (p : graph.Pattern) : signature.shapes.child p = .ok (Patterns.child p) := by
  unfold signature.shapes.child Patterns.child
  cases p.kind <;> rfl

theorem child_spells (h : Patterns.child p = some c) : spelled p = none := by
  unfold Patterns.child at h
  unfold spelled
  cases eq : p.kind <;> simp_all

/-- One pattern is added to one stored list. -/
structure Put (a : graph.Graph) (at' : Nat) (v : alloc.vec.Vec graph.Pattern) (p : graph.Pattern)
    (b : graph.Graph) : Prop where
  program : b = {a with patterns := b.patterns}
  count : b.patterns.val.length = a.patterns.val.length
  added : ∃ w, b.patterns.val[at']? = some w ∧ w.val = v.val ++ [p]
  kept : Keeps a b (· = at')

theorem put_runs (read : a.patterns.val[c.val]? = some v) (p : graph.Pattern)
    (room : v.val.length < Usize.max) : signature.shapes.put a c p ⦃ b => Put a c.val v p b ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨w,run,eq⟩ := RustM2.push v p room
  unfold signature.shapes.put
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,read,run]
  have shape : (⟨a.patterns.slice.set_opt c (some w)⟩ : alloc.vec.Vec _) = RustM3.write a.patterns c w := rfl
  refine returns rfl ⟨rfl,?_,⟨w,?_,eq⟩,?_⟩
  · simp only [shape,RustM3.write_val,List.length_set]
  · simp only [shape,RustM3.write_val]
    exact List.getElem?_set_self low
  · intro i x out old
    simp only [shape,RustM3.write_val]
    rwa [List.getElem?_set_ne (by omega)]

/-- A new list is stored at the end. Only the records of its captures are
its own. -/
structure Laid (a : graph.Graph) (v : alloc.vec.Vec graph.Pattern) (id : graph.Patterns)
    (b : graph.Graph) : Prop where
  place : id.val = a.patterns.val.length
  program : b = {a with patterns := b.patterns}
  added : ∃ w, b.patterns.val = a.patterns.val ++ [w] ∧ List.Forall₂ Twin v.val w.val

private theorem slots (id i : Usize) (v : alloc.vec.Vec graph.Pattern) (before rest : List graph.Pattern)
    (shape : v.val = before ++ rest) (pos : i.val = before.length) :
    graph.Graph.signature_loop v id i ⦃ w => ∃ after, w.val = before ++ after ∧ List.Forall₂ Twin rest after ⦄ := by
  induction rest generalizing i v before with
  | nil =>
    have last : v.val[i.val]? = none := by simp [shape,pos]
    rw [graph.Graph.signature_loop.eq_def]
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,last]
    exact returns rfl ⟨[],by rw [show (⟨v.slice.set_opt i none⟩ : alloc.vec.Vec _) = v from
      RustM3.Slots.untouched _ _,shape],.nil⟩
  | cons q qs ih =>
    have read : v.val[i.val]? = some q := by simp [shape,pos]
    have more := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    have next := RustM3.Layout.inc_val i more
    have run : ∃ r, Twin q r ∧ graph.Graph.signature_loop v id i =
        graph.Graph.signature_loop (RustM3.write v i r) id (RustM3.Layout.inc i) := by
      rw [graph.Graph.signature_loop.eq_def v id i]
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,read]
      cases kind : q.kind
      case Bind b =>
        cases slot : b.record <;> simp only [slot,bind_ok,ite_true,Bool.false_eq_true,ite_false] <;>
          refine ⟨_,?_,rfl⟩ <;> exact ⟨by simp [Patterns.child,kind],by simp [spelled,kind],rfl⟩
      all_goals
        simp only [bind_ok]
        refine ⟨_,?_,rfl⟩
        exact ⟨by simp [Patterns.child,kind],by simp [spelled,kind],rfl⟩
    obtain ⟨r,twin,eq⟩ := run
    rw [eq]
    have changed : (RustM3.write v i r).val = (before ++ [r]) ++ qs := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    refine WP.spec_mono (ih (RustM3.Layout.inc i) _ _ changed (by simp [next,pos])) ?_
    rintro w ⟨after,eq,twins⟩
    exact ⟨r::after,by rw [eq]; simp,.cons twin twins⟩

theorem signature_runs (a : graph.Graph) (v : alloc.vec.Vec graph.Pattern)
    (room : a.patterns.val.length < Usize.max) :
    graph.Graph.signature a v ⦃ id b => Laid a v id b ⦄ := by
  unfold graph.Graph.signature
  dsimp only
  refine WP.spec_bind (slots (alloc.vec.Vec.len a.patterns) 0#usize v [] v.val rfl rfl) ?_
  rintro w ⟨after,eq,twins⟩
  obtain ⟨z,run,grown⟩ := RustM2.push a.patterns w room
  rw [run,bind_ok]
  exact returns rfl ⟨by simp,rfl,w,grown,by rw [eq]; simpa using twins⟩

/-- An item of a kept group is a leaf or leads to the same list as before. -/
def Same (p q : graph.Pattern) : Prop := Patterns.child p = none ∨ Patterns.child p = Patterns.child q

theorem same_item_runs (read : a.patterns.val[c.val]? = some w) (p : graph.Pattern) (i : Usize) :
    signature.shapes.same_item a p c i ⦃ b => b = true →
      Patterns.child p = none ∨ ∃ q, w.val[i.val]? = some q ∧ Patterns.child p = Patterns.child q ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).1
  unfold signature.shapes.same_item
  rw [child_run,bind_ok]
  cases down : Patterns.child p with
  | none =>
    dsimp only
    refine via (fun _ => True) ?_ (fun b _ => returns rfl fun _ => .inl rfl)
    cases p.kind
    case Bind b => dsimp only; cases b.mode <;> simp only [bind_ok] <;> split <;> exact returns rfl trivial
    all_goals exact returns rfl trivial
  | some sub =>
    dsimp only
    step with items_low low as ⟨s,x,found,eq⟩
    cases Option.some.inj (read.symm.trans found)
    step with fetched as ⟨o,at'⟩
    cases o with
    | none => exact returns rfl (by simp)
    | some q =>
      dsimp only
      rw [child_run,bind_ok]
      cases other : Patterns.child q with
      | none => exact returns rfl (by simp)
      | some same =>
        refine returns rfl fun h => .inr ⟨q,by rw [← eq]; exact at'.symm,?_⟩
        rw [other,of_decide_eq_true h]

private theorem unchanged_loop (read : a.patterns.val[c.val]? = some w) : ∀ (ps : List graph.Pattern)
    (it : Cursor graph.Pattern), Rest it.iter ps → it.count.val + ps.length = w.val.length →
      signature.shapes.unchanged_loop it a c ⦃ b => b = true → List.Forall₂ Same ps (w.val.drop it.count.val) ⦄ := by
  have most := w.property
  intro ps
  induction ps with
  | nil =>
    intro it rest size
    rw [signature.shapes.unchanged_loop.eq_def,RustM4.last rest,bind_ok]
    refine returns rfl fun _ => ?_
    rw [List.drop_eq_nil_of_le (by simp at size; omega)]
    exact .nil
  | cons p ps ih =>
    intro it rest size
    simp only [List.length_cons] at size
    obtain ⟨j,next,after,count⟩ := RustM4.advance rest (by simp only [List.length_cons]; omega)
    rw [signature.shapes.unchanged_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with same_item_runs read as ⟨same,ok⟩
    split
    · refine WP.spec_mono (ih j after (by omega)) fun b later yes => ?_
      have low : it.count.val < w.val.length := by omega
      rw [List.drop_eq_getElem_cons low]
      refine .cons ?_ (by rw [← count]; exact later yes)
      rcases ok ‹_› with leaf | ⟨q,found,eq⟩
      · exact .inl leaf
      · rw [List.getElem?_eq_getElem low] at found
        cases found
        exact .inr eq
    · exact returns rfl (by simp)

theorem unchanged_runs (down : Patterns.child p = some d) (first : a.patterns.val[d.val]? = some v)
    (read : a.patterns.val[c.val]? = some w) :
    signature.shapes.unchanged a p c ⦃ b => b = true → List.Forall₂ Same v.val w.val ⦄ := by
  have one := (List.getElem?_eq_some_iff.mp first).1
  have two := (List.getElem?_eq_some_iff.mp read).1
  unfold signature.shapes.unchanged
  rw [child_run,down,bind_ok]
  dsimp only
  step with items_low one as ⟨s,x,found,eq⟩
  cases Option.some.inj (first.symm.trans found)
  step with items_low two as ⟨z,y,other,same⟩
  cases Option.some.inj (read.symm.trans other)
  split
  · exact returns rfl (by simp)
  · rename_i equal
    have size : v.val.length = w.val.length := by
      have : s.val.length = z.val.length := by simpa using equal
      rwa [eq,same] at this
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
    refine WP.spec_mono (unchanged_loop read v.val _ (by rw [← eq]; exact RustM2.rest_start s)
      (by simpa using size)) fun b later yes => ?_
    simpa using later yes

end RustM4.Configured.SourceChoosing
