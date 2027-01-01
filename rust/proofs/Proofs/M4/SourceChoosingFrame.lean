import Proofs.M4.SourceChoosingMerge

/-! The merge loop. Each group is opened once, so the groups that are left
and the items ahead of the cursor bound the number of steps. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g a b : graph.Graph} {ns ws rs : List Nat} {owner : Option graph.Instance} {out parent : graph.Patterns}
  {c : signature.shapes.Composition} {fs : List signature.shapes.Step} {s : scope.Scopes} {f : «structure».Facts}
  {t : overlay.Map} {R : graph.Node → Prop} {M N : Nat} {o : Nat → Prop}

/-- A finished frame has filled its parent. The caller goes on from there. -/
theorem frame_runs (w : World g s f t R) (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : ns.length < Usize.max) (known : ∀ i, owner = some i → i.val < g.bodies.val.length)
    {Q : Option graph.Instance × scope.Index Unit × scope.Index Unit × graph.Patterns ×
      walk.Pending signature.shapes.Step × graph.Graph → Prop} :
    ∀ (z : Nat) (c : signature.shapes.Composition) (a : graph.Graph) (ws rs : List Nat)
      (fs : List signature.shapes.Step) (o : Nat → Prop) (list : graph.Patterns) (i : Usize)
      (parent : graph.Patterns) (L v : alloc.vec.Vec graph.Pattern),
      (rs.map (width g)).sum + (L.val.length - i.val) = z →
      Mixing g ns owner out c a ws rs (.Item list i parent :: fs) →
      g.patterns.val[list.val]? = some L →
      (∀ i, o i → g.patterns.val.length ≤ i ∧ i < a.patterns.val.length) → o parent.val →
      a.patterns.val[parent.val]? = some v →
      v.val.length + ws.length + rs.length < Usize.max →
      a.patterns.val.length + rs.length < Usize.max → fs.length + 2 * rs.length + 2 ≤ Usize.max →
      (∀ c' b ws' rs' zs, Mixing g ns owner out c' b ws' rs' fs →
        Fills g ns o parent.val a ws rs b ws' rs' zs → signature.shapes.Composition.merge_loop c' b s ⦃ Q ⦄) →
      signature.shapes.Composition.merge_loop c a s ⦃ Q ⦄ := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
  intro c a ws rs fs o list i parent L v size state readL opens here readV room lists stack next
  have lowL := (List.getElem?_eq_some_iff.mp readL).1
  have most := L.property
  have count := state.count
  obtain ⟨q,pop,rest⟩ := state.work.pop
  rw [signature.shapes.Composition.merge_loop.eq_def,pop,bind_ok]
  simp only [uncurry_apply_pair]
  have keptL := state.old list.val L (by simp) readL
  step with items_low (List.getElem?_eq_some_iff.mp keptL).1 as ⟨items,x,found,content⟩
  cases Option.some.inj (keptL.symm.trans found)
  step with fetched as ⟨e,at'⟩
  rw [content] at at'
  cases e with
  | none =>
    exact next {c with work := q} a ws rs [] ⟨state.owner,state.output,state.program,state.count,state.old,
      state.names,state.groups,rest⟩ (.refl ..)
  | some p =>
    have ahead : i.val < L.val.length := (List.getElem?_eq_some_iff.mp at'.symm).1
    have mem : p ∈ L.val := List.mem_of_getElem? at'.symm
    have succ : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := RustM3.Layout.inc_val i (by omega)
    simp only [lift,bind_ok]
    step with push_runs rest _ (by omega) as ⟨q1,work⟩
    -- the rest of this list, after `p` is done
    have resume : ∀ c' b ws' rs' zs, Mixing g ns owner out c' b ws' rs'
        (.Item list (core.num.Usize.saturating_add i 1#usize) parent :: fs) →
        Fills g ns o parent.val a ws rs b ws' rs' zs →
        signature.shapes.Composition.merge_loop c' b s ⦃ Q ⦄ := by
      intro c' b ws' rs' zs later F
      obtain ⟨u,readU,eq⟩ := F.filled v readV
      obtain ⟨n,sure,paid⟩ := F.weight
      have long := sure.long
      have grown := F.count
      have total := F.lists
      have less := F.less
      refine ih _ ?_ c' b ws' rs' fs o list _ parent L u rfl later readL
        (fun j open' => ⟨(opens j open').1,by have := (opens j open').2; omega⟩) here readU
        (by rw [eq,List.length_append]; omega) (by omega) (by omega) ?_
      · rw [succ]; omega
      · intro c'' b'' ws'' rs'' ys last G
        exact next c'' b'' ws'' rs'' _ last (F.trans G here (opens _ here).2)
    have bounds := opens _ here
    refine WP.spec_bind (item_runs (o := o) w shelf names few known (c := {c with work := q1})
      ⟨state.owner,state.output,state.program,state.count,state.old,state.names,state.groups,work⟩ readL mem
      bounds.1 readV (by omega) (by omega) (by simp only [List.length_cons]; omega)) ?_
    rintro ⟨c1,b⟩ result
    simp only [uncurry_apply_pair] at result ⊢
    rcases result with ⟨ws1,zs,later,F⟩ | ⟨d,V,e,new,down,readD,left,empty,laid,inner⟩
    · exact resume c1 b ws1 rs zs later F
    · have lowD := (List.getElem?_eq_some_iff.mp readD).1
      have total : (rs.map (width g)).sum = width g d.val + ((rs.erase d.val).map (width g)).sum :=
        (List.sum_map_erase (width g) left).symm
      have wide := width_eq readD
      have fewer := List.length_erase_of_mem left
      have some := List.length_pos_of_mem left
      obtain ⟨w0,stored,twins⟩ := laid.added
      have place := laid.place
      have grown : b.patterns.val.length = a.patterns.val.length + 1 := by rw [stored]; simp
      have none' : w0.val = [] := by
        rw [empty] at twins
        cases eq : w0.val with
        | nil => rfl
        | cons x xs => rw [eq] at twins; cases twins
      have readN : b.patterns.val[new.val]? = Option.some w0 := by rw [stored,place]; simp
      refine ih _ ?_ c1 b ws (rs.erase d.val) _ (fun i => o i ∨ i = a.patterns.val.length) d 0#usize new V w0 rfl
        inner readD ?_ (.inr place) readN (by rw [none']; simp only [List.length_nil]; omega) (by omega)
        (by simp only [List.length_cons]; omega) ?_
      · have zero : (0#usize).val = 0 := rfl
        omega
      · rintro j (open' | rfl)
        · exact ⟨(opens j open').1,by have := (opens j open').2; omega⟩
        · exact ⟨count,by omega⟩
      · intro c2 b2 ws2 rs2 zs after F
        have F' := F
        rw [place] at F'
        obtain ⟨q2,pop2,rest2⟩ := after.work.pop
        rw [signature.shapes.Composition.merge_loop.eq_def,pop2,bind_ok]
        simp only [uncurry_apply_pair]
        obtain ⟨w1,readW,eq⟩ := F.filled w0 readN
        rw [none',List.nil_append] at eq
        obtain ⟨n1,sure,_⟩ := F.weight
        obtain ⟨m,_,below⟩ := shelf.sure (o := o) after.old (fun j open' => (opens j open').1) readD
        have closed : ¬o new.val := fun open' => by have := (opens _ open').2; omega
        have before : ¬o d.val := fun open' => by have := (opens _ open').1; omega
        step with closing_runs down (after.old d.val V (by simp) readD) readW before closed below
          (by rw [eq]; exact sure.close fun _ h => .inl h) (by rw [eq]; exact F.listed)
          (names L (List.mem_of_getElem? readL) p mem).2 as ⟨r,ends⟩
        have old : b.patterns.val[parent.val]? = Option.some v := by
          rw [stored,List.getElem?_append_left bounds.2,readV]
        have readP := F.kept parent.val v (by omega) old
        cases r with
        | none =>
          exact resume _ b2 ws2 rs2 [] ⟨after.owner,after.output,after.program,after.count,after.old,after.names,
            after.groups,rest2⟩ (.group laid empty F' (fun _ _ => by omega) (.nothing b2)
              (fun _ no => absurd no List.not_mem_nil) left here bounds.2)
        | some x =>
          obtain ⟨listed,k,small,walk⟩ := ends x rfl
          step with put_runs readP x (by omega) as ⟨b3,put⟩
          refine resume _ b3 ws2 rs2 [x] ⟨after.owner,after.output,by rw [put.program,after.program],
            by rw [put.count]; exact after.count,fun j y no read => ?_,after.names,after.groups,rest2⟩
            (.group laid empty F' (fun j other => ?_) (.put put readP walk) listed left here bounds.2)
          · have := (List.getElem?_eq_some_iff.mp read).1
            exact put.kept j y (by omega) (after.old j y no read)
          · rw [other.unique sure]; exact small

end RustM4.Configured.SourceChoosing
