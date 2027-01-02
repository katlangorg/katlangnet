import Proofs.M4.SourceScheduledReadingsVisits
import Proofs.M4.ChildOrder

/-! Every task of the walk, and the walk itself. The clock pays for each
task, and the nesting of the program bounds the tasks that wait. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open exposure.checks (Task Denied Walk)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Walk} {P m k l q h u r n b d e c M : Nat}
  {site id : graph.Instance} {i outer receiver : graph.Node} {w : walk.Pending Task} {t : Task}

/-- A task as high as the one that it replaces. -/
theorem Room.again_runs (r : Room g m k h (k+1) w) (cap : m ≤ Usize.max) (ok : Held g (h+1) t) :
    walk.Pending.push w t ⦃ z => Room g m k h k z ⦄ := by
  obtain ⟨c,heap,fit⟩ := r
  obtain ⟨z,run,next⟩ := finishes (heap.push_runs (y := t)
    ⟨h+1,ok,by rw [Nat.mul_succ]; omega⟩ (by omega) cap)
  exact returns run ⟨c+1,next,by omega⟩

/-- What one task leaves. -/
structure Done (g : graph.Graph) (P m k h u n b d e : Nat) (x y : Walk) : Prop where
  work : Room g m k h u y.work
  going : Going g P n b d e y
  on : Onward x.paths y.paths

private theorem of_same (r : Room g m k h u y.work) (o : Going g P n b d e y)
    (same : y.paths = x.paths) : Done g P m k h u n b d e x y :=
  ⟨r,o,by rw [same]; exact .refl _⟩

theorem dotted_runs (z : Walked p g s f map a P m l q) (o : Going g P n b (d+1) e x)
    (own : Owned g a x) (r : Room g m k h (u+1) x.work) (at_ : site.val < g.bodies.val.length)
    (low : Stored g outer) (inner : Nested g h (.inr receiver)) :
    Walk.dotted x g ⟨s,f,map⟩ a site outer receiver ⦃ y => Done g P m k h u n b d e x y ⦄ := by
  have lessen := o.less le_rfl le_rfl (Nat.le_succ d) le_rfl
  unfold Walk.dotted
  go nested_head_runs inner as start ok
  have stored := ok.low_node
  go stored_runs stored as v _
  refine via (fun _ => True) (by quick) fun b0 _ => ?_
  split
  · go edges_runs z.fit low inner.finite as w1 ⟨c,pile⟩
    dsimp only
    go level_runs z.view.ground (z.view.count ▸ at_) as l1 _
    refine via (fun y => Along g P n b d e x y) ?_ fun y on => ?_
    · split
      · go waiting_runs z o own at_ stored pile as ⟨y,w2⟩ on
        exact returns rfl on
      · go provided_runs z.view z.tree o.targets at_ stored as issue good
        cases issue with
        | none =>
          dsimp only
          go steps_runs z.view z.tree at_ pile as ⟨t1,w2⟩ good1
          simp only [uncurry_apply_pair]
          obtain ⟨y,run,o1,same,same1⟩ := finishes (note_runs o good1)
          exact returns run ⟨o1,same,by rw [same1]; exact .refl _⟩
        | some v1 =>
          dsimp only
          obtain ⟨y,run,o1,same,same1⟩ := finishes (note_runs o good)
          exact returns run ⟨o1,same,by rw [same1]; exact .refl _⟩
    · refine via (fun _ => True) (by quick) fun b1 _ => ?_
      have r1 : Room g m k h (u+1) y.work := on.work.symm ▸ r
      split
      · go Room.push_runs (u := u) r1 z.top (t := .Expression site start) ⟨at_,ok⟩ as w2 next
        exact returns rfl ⟨next,on.going.task w2,on.on⟩
      · exact returns rfl ⟨r1.less (Nat.le_succ u),on.going,on.on⟩
  · go Room.push_runs (u := u) r z.top (t := .Expression site receiver) ⟨at_,inner⟩ as w2 next
    exact returns rfl ⟨next,lessen.task w2,.refl _⟩

private theorem argued {v : alloc.vec.Vec graph.Node}
    (ok : ∀ z ∈ arguments v.val, Nested g h (.inr z.1)) : ∀ n ∈ v.val, Nested g h (.inr n) := by
  intro n hit
  obtain ⟨j,low,read⟩ := List.mem_iff_getElem.mp hit
  exact ok (n,.inl j) (List.mem_map.mpr ⟨(n,j),by
    rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem low,read],rfl⟩)

theorem visits_runs (z : Walked p g s f map a P m l q) (o : Going g P (n+1) (b+1) (d+1) e x)
    (own : Owned g a x) (r : Room g m k h (k+1) x.work) (enough : l + 1 ≤ k)
    (at_ : site.val < g.bodies.val.length) (inner : Nested g (h+1) (.inr i)) :
    Walk.visit x g ⟨s,f,map⟩ a site i ⦃ y => Done g P m k h 0 n b d e x y ⦄ := by
  have low := inner.low_node
  have room := o.nodes.2
  unfold Walk.visit
  go insert_any o.nodes.1 site i () (by omega) as ⟨fresh,t⟩ ⟨ok,old,new⟩
  simp only [uncurry_apply_pair]
  have next : Going g P n (b+1) (d+1) e {x with nodes := t} := o.node ok (by
    cases fresh with
    | false => rw [old rfl]; exact Nat.le_succ _
    | true => rw [(new rfl).2.1,List.length_append]; exact le_rfl)
  have last : Going g P n b d e {x with nodes := t} :=
    next.less le_rfl (Nat.le_succ b) (Nat.le_succ d) le_rfl
  split
  swap
  · exact returns rfl ⟨r.less (Nat.zero_le _),last,.refl _⟩
  have whole := inner
  cases inner with
  | @node _ _ v xs read list each block =>
    rw [(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : v.term
    case Read w1 =>
      dsimp only
      go provided_runs z.view z.tree o.targets at_ low as issue good
      obtain ⟨y,run,o1,same,same1⟩ := finishes
        (note_runs (x := {x with nodes := t}) (next.less le_rfl (Nat.le_succ b) le_rfl le_rfl) good)
      exact returns run ⟨by rw [same]; exact r.less (Nat.zero_le _),o1,by rw [same1]; exact .refl _⟩
    case Block i1 =>
      dsimp only
      go Room.push_runs (u := k) r z.top (t := .Body i1) (block i1 eq) as w1 more
      exact returns rfl ⟨more.less (Nat.zero_le _),last.task w1,.refl _⟩
    case Call f1 args =>
      dsimp only
      rw [eq] at list
      obtain ⟨v1,at1,same⟩ := Option.map_eq_some_iff.mp list
      subst same
      have stored : args.val < g.rows.val.length := (List.getElem?_eq_some_iff.mp at1).choose
      go wait_runs (x := {x with nodes := t}) (u := 1) z.top (r.less (by omega)) (next.less le_rfl
        le_rfl (Nat.le_succ d) le_rfl) at_ stored z.thin (fun v2 at2 => by
          cases Option.some.inj (at1.symm.trans at2)
          exact argued fun z1 hit => each z1 (List.mem_cons_of_mem _ hit))
        as x1 ⟨r1,o1,same1,_⟩
      go Room.push_runs (u := 0) r1 z.top (t := .Expression site f1)
        ⟨at_,each _ List.mem_cons_self⟩ as w1 more
      exact returns rfl ⟨more,o1.task w1,same1.onward⟩
    case Dot receiver member o1 args k1 =>
      dsimp only
      rw [eq] at list
      have inner1 : Nested g h (.inr receiver) := by
        cases args with
        | none =>
          cases Option.some.inj list
          exact each _ List.mem_cons_self
        | some args =>
          obtain ⟨v1,at1,same⟩ := Option.map_eq_some_iff.mp list
          subst same
          exact each _ List.mem_cons_self
      refine via (fun y => Room g m k h 1 y.work ∧ Going g P n b (d+1) e y ∧ PathCharge x.paths y.paths)
        ?_ fun x1 ⟨r1,o1,same1⟩ => ?_
      · cases args with
        | none =>
          exact returns rfl ⟨r.less (by omega),next.less le_rfl (Nat.le_succ b) le_rfl le_rfl,.refl _⟩
        | some args =>
          dsimp only
          obtain ⟨v1,at1,same⟩ := Option.map_eq_some_iff.mp list
          subst same
          have stored : args.val < g.rows.val.length := (List.getElem?_eq_some_iff.mp at1).choose
          obtain ⟨y,run,room,going,path,_⟩ := finishes (wait_runs (x := {x with nodes := t}) (u := 1) z.top
            (r.less (by omega)) next at_ stored z.thin (fun v2 at2 => by
              cases Option.some.inj (at1.symm.trans at2)
              exact argued fun z1 hit =>
                each z1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))))
          exact returns run ⟨room,going,path⟩
      · obtain ⟨y,run,ok⟩ := finishes (dotted_runs (u := 0) z o1
          (by unfold Owned at own ⊢; rw [same1.onward.limit]; exact own) r1 at_ low inner1)
        exact returns run ⟨ok.work,ok.going,same1.onward.trans ok.on⟩
    all_goals
      dsimp only
      go r.again_runs z.top (t := .Children site i 0#usize) ⟨at_,whole⟩ as w1 more
      exact returns rfl ⟨more.less (Nat.zero_le _),last.task w1,.refl _⟩

end RustM4.Configured.SourceScheduledReadings
