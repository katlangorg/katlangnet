import Proofs.M4.SourceCollectingWalks
import Proofs.M4.SourceScheduledReadingsDenials
import Proofs.M4.ChildOrder

/-! Every task of the metered check, and its loop. One unit pays for each
task, and no task adds more than one read, one list, one refusal, one path
and two tasks without a payment of its own. -/

namespace RustM4.Configured.SourceCollecting.Checker

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open SourceScheduledReadings (Stored Held Pile Nested Placed Reported reported_none reported_some
  placed_none placed_some insert_any nested_head_runs denial_runs branch_runs provided_runs
  steps_runs edges_runs denoted_runs)
open exposure.checks (Task Denied)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : exposure.checks.Walk} {P n b d e u h c M : Nat}
  {site from_ : graph.Instance} {i outer receiver : graph.Node} {w : walk.Pending graph.Node}
  {t : Task} {j : Usize}

private theorem note_runs (o : Going g P n b (d+1) e u x) {t : Option Denied} (ok : Reported g t) :
    exposure.checks.Walk.note x t ⦃ y => Went g P n b d e u x y ⦄ := by
  have idle : Going g P n b d e u x := o.less le_rfl le_rfl (Nat.le_succ d) le_rfl le_rfl
  unfold exposure.checks.Walk.note
  cases t with
  | none => exact returns rfl idle.went
  | some v =>
    dsimp only
    have room := o.denied
    obtain ⟨vs,push,all⟩ := RustM2.push x.denied v (by omega)
    rw [push,bind_ok]
    refine returns rfl ⟨⟨o.bodies,o.nodes,o.bundles,o.targets,?_,fun z hit => ?_,o.paths,o.work⟩,
      le_rfl⟩
    · dsimp only
      rw [all,List.length_append,List.length_singleton]
      omega
    · have hit : z ∈ x.denied.val ++ [v] := all ▸ hit
      rcases List.mem_append.mp hit with hit | hit
      · exact o.reads z hit
      · cases List.mem_singleton.mp hit
        exact ok v rfl

private theorem stride_runs (z : Walked p g s f map a P) (o : Going g P n b d e u x)
    (at_ : site.val < g.bodies.val.length) (inside : from_.val < p.bodies.val.length)
    (pile : Pile (Stored g) M c w) :
    katlang_kernel.exposure.checks.Walk.stride x g ⟨s,f,map⟩ a site from_ w ⦃ v y t =>
      Reported g v.2 ∧ Placed p v.1 ∧ Went g P n b d e u x y ∧
        (v.1 = none ∨ ∃ j, c = j+1 ∧ Pile (Stored g) M j t) ⦄ := by
  have still := o.went
  unfold katlang_kernel.exposure.checks.Walk.stride
  go pile.pop_runs as ⟨t,w1⟩ ⟨_,each⟩
  simp only [uncurry_apply_pair]
  cases t with
  | none => exact returns rfl ⟨reported_none g,placed_none p,still,.inl rfl⟩
  | some read =>
    obtain ⟨low,j,same,rest⟩ := each read rfl
    dsimp only
    go stored_runs low as v here
    cases eq : v.term
    case Dot receiver member o1 args k1 =>
      dsimp only
      go place_runs z.view z.ends z.few z.cap o.paths inside .Fixed as ⟨r1,c1⟩ ⟨placed,ok,on⟩
      simp only [uncurry_apply_pair]
      have next : Went g P n b d e u x {x with paths := c1} := o.path ok on.left
      cases r1 with
      | none => exact returns rfl ⟨reported_none g,placed_none p,next,.inl rfl⟩
      | some owner =>
        dsimp only
        go member_runs z.view.ground owner member as r2 found
        cases r2 with
        | none =>
          dsimp only
          refine via (fun _ => True) ?_ fun b1 _ => ?_
          · unfold «structure».Facts.branch_member
            go index_runs z.view.held.branches owner member as r3 _
            exact returns rfl trivial
          split
          · go branch_runs read receiver member low as v1 good
            exact returns rfl ⟨reported_some good,placed_none p,next,.inl rfl⟩
          · exact returns rfl ⟨reported_none g,placed_none p,next,.inl rfl⟩
        | some m1 =>
          dsimp only
          obtain ⟨b1,run,_⟩ := finishes
            (SourceScheduledReadings.usable_runs z.view ok.base (found m1 rfl) .Fixed)
          rw [show exposure.crossing.Crossings.usable c1 g ⟨s,f,map⟩ m1 .Fixed = .ok b1 from run,
            bind_ok]
          split
          · go denial_runs z.view.toView z.tree at_ (found m1 rfl) low receiver false as issue good
            split
            · exact returns rfl ⟨good,placed_none p,next,.inl rfl⟩
            · go z.view.property (found m1 rfl) as v1 ⟨low1,_⟩
              exact returns rfl ⟨reported_none g,placed_some low1,next,.inr ⟨j,same,rest⟩⟩
          · exact returns rfl ⟨reported_none g,placed_none p,next,.inl rfl⟩
    all_goals exact returns rfl ⟨reported_none g,placed_none p,still,.inl rfl⟩

private theorem waiting_loop (z : Walked p g s f map a P) (at_ : site.val < g.bodies.val.length) :
    ∀ c (v : Option graph.Instance) (x : exposure.checks.Walk) (w : walk.Pending graph.Node)
      (t : Option Denied), Going g P n b d e u x → Placed p v → Pile (Stored g) M c w →
        Reported g t →
          katlang_kernel.exposure.checks.Walk.waiting_loop v x g s f map a site w t ⦃ y _ t' =>
            Reported g t' ∧ Went g P n b d e u x y ⦄ := by
  have stop : ∀ (x : exposure.checks.Walk) (w : walk.Pending graph.Node) (t : Option Denied),
      katlang_kernel.exposure.checks.Walk.waiting_loop none x g s f map a site w t = .ok (x,w,t) := by
    intro x w t
    rw [katlang_kernel.exposure.checks.Walk.waiting_loop.eq_def]
  intro c
  induction c with
  | zero =>
    intro v x w t o placed pile ok
    cases v with
    | none => exact returns (stop x w t) ⟨ok,o.went⟩
    | some from_ =>
      rw [katlang_kernel.exposure.checks.Walk.waiting_loop.eq_def]
      dsimp only
      go stride_runs z o at_ (placed from_ rfl) pile as ⟨⟨next,found⟩,y,w1⟩ ⟨good,_,on,last⟩
      simp only [uncurry_apply_pair]
      rcases last with same | ⟨j,bad,_⟩
      · dsimp only at same
        subst same
        exact returns (stop y w1 found) ⟨good,on⟩
      · omega
  | succ c ih =>
    intro v x w t o placed pile ok
    cases v with
    | none => exact returns (stop x w t) ⟨ok,o.went⟩
    | some from_ =>
      rw [katlang_kernel.exposure.checks.Walk.waiting_loop.eq_def]
      dsimp only
      go stride_runs z o at_ (placed from_ rfl) pile as ⟨⟨next,found⟩,y,w1⟩
        ⟨good,placed1,on,last⟩
      simp only [uncurry_apply_pair]
      rcases last with same | ⟨j,eq,rest⟩
      · dsimp only at same
        subst same
        exact returns (stop y w1 found) ⟨good,on⟩
      · obtain rfl : c = j := by omega
        obtain ⟨⟨y1,w2,t1⟩,run,good1,on1⟩ :=
          finishes (ih next y w1 found on.going placed1 rest good)
        exact returns run ⟨good1,on.trans on1⟩

private theorem waiting_runs (z : Walked p g s f map a P) (o : Going g P n b (d+1) e u x)
    (at_ : site.val < g.bodies.val.length) (low : Stored g i) (pile : Pile (Stored g) M c w) :
    katlang_kernel.exposure.checks.Walk.waiting x g ⟨s,f,map⟩ a site i w ⦃ y _ =>
      Went g P n b d e u x y ⦄ := by
  unfold katlang_kernel.exposure.checks.Walk.waiting
  go denoted_runs z.view low as v placed
  dsimp only
  go waiting_loop z at_ c v x w none o placed pile (reported_none g) as ⟨y,w1,t⟩ ⟨good,on⟩
  simp only [uncurry_apply_pair]
  go note_runs on.going good as y1 last
  exact returns rfl (on.trans last)

/-- A read through a receiver leaves one expression below it. -/
private theorem dotted_runs (z : Walked p g s f map a P) (o : Going g P n b (d+1) e (u+1) x)
    (at_ : site.val < g.bodies.val.length) (low : Stored g outer)
    (inner : Nested g h (.inr receiver)) :
    katlang_kernel.exposure.checks.Walk.dotted x g ⟨s,f,map⟩ a site outer receiver ⦃ y =>
      Went g P n b d e u x y ⦄ := by
  unfold katlang_kernel.exposure.checks.Walk.dotted
  go nested_head_runs inner as start ok
  have stored := ok.low_node
  go stored_runs stored as v _
  refine via (fun _ => True) (by quick) fun b0 _ => ?_
  split
  · go edges_runs z.fit low inner.finite as w1 ⟨c,pile⟩
    dsimp only
    go level_runs z.view.ground (z.view.count ▸ at_) as l1 _
    refine via (fun y => Went g P n b d e (u+1) x y) ?_ fun y on => ?_
    · split
      · go waiting_runs z o at_ stored pile as ⟨y,w2⟩ on
        exact returns rfl on
      · go provided_runs z.view z.tree o.targets at_ stored as issue good
        cases issue with
        | none =>
          dsimp only
          go steps_runs z.view z.tree at_ pile as ⟨t1,w2⟩ good1
          simp only [uncurry_apply_pair]
          exact note_runs o good1
        | some v1 =>
          dsimp only
          obtain ⟨y,run,ok⟩ := finishes (note_runs o good)
          exact returns run ok
    · refine via (fun _ => True) (by quick) fun b1 _ => ?_
      split
      · go on.going.push_runs (t := .Expression site start) ⟨h,at_,ok⟩ as w2 next
        exact returns rfl ⟨next,on.down⟩
      · exact returns rfl ⟨on.going.less le_rfl le_rfl le_rfl le_rfl (Nat.le_succ u),on.down⟩
  · go o.push_runs (t := .Expression site receiver) ⟨h,at_,inner⟩ as w2 next
    exact returns rfl ⟨next.less le_rfl le_rfl (Nat.le_succ d) le_rfl le_rfl,le_rfl⟩

private theorem argued {v : alloc.vec.Vec graph.Node}
    (ok : ∀ z ∈ arguments v.val, Nested g h (.inr z.1)) :
    ∀ n ∈ v.val, ∃ h, Nested g h (.inr n) := by
  intro n hit
  obtain ⟨j,low,read⟩ := List.mem_iff_getElem.mp hit
  exact ⟨h,ok (n,.inl j) (List.mem_map.mpr ⟨(n,j),by
    rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem low,read],rfl⟩)⟩

private theorem visits_runs (z : Walked p g s f map a P)
    (o : Going g P (n+1) (b+1) (d+1) e (u+1) x) (at_ : site.val < g.bodies.val.length)
    (inner : Nested g h (.inr i)) :
    katlang_kernel.exposure.checks.Walk.visit x g ⟨s,f,map⟩ a site i ⦃ y => Went g P n b d e u x y ⦄ := by
  have low := inner.low_node
  have room := o.nodes.2
  unfold katlang_kernel.exposure.checks.Walk.visit
  go insert_any o.nodes.1 site i () (by omega) as ⟨fresh,t⟩ ⟨ok,old,new⟩
  simp only [uncurry_apply_pair]
  have next : Going g P n (b+1) (d+1) e (u+1) {x with nodes := t} := o.node ok (by
    cases fresh with
    | false => rw [old rfl]; exact Nat.le_succ _
    | true => rw [(new rfl).2.1,List.length_append]; exact le_rfl)
  have last : Going g P n b d e (u+1) {x with nodes := t} :=
    next.less le_rfl (Nat.le_succ b) (Nat.le_succ d) le_rfl le_rfl
  split
  swap
  · exact returns rfl ⟨last.less le_rfl le_rfl le_rfl le_rfl (Nat.le_succ u),le_rfl⟩
  have whole := inner
  cases inner with
  | @node h _ v xs read list each block =>
    rw [(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : v.term
    case Read w1 =>
      dsimp only
      go provided_runs z.view z.tree o.targets at_ low as issue good
      obtain ⟨y,run,ok⟩ := finishes (note_runs (x := {x with nodes := t})
        (next.less le_rfl (Nat.le_succ b) le_rfl le_rfl (Nat.le_succ u)) good)
      exact returns run ⟨ok.going,ok.down⟩
    case Block i1 =>
      dsimp only
      go last.push_runs (t := .Body i1) ⟨h,block i1 eq⟩ as w1 more
      exact returns rfl ⟨more,le_rfl⟩
    case Call f1 args =>
      dsimp only
      rw [eq] at list
      obtain ⟨v1,at1,same⟩ := Option.map_eq_some_iff.mp list
      subst same
      have stored : args.val < g.rows.val.length := (List.getElem?_eq_some_iff.mp at1).choose
      go rows_runs (x := {x with nodes := t})
        (next.less le_rfl le_rfl (Nat.le_succ d) le_rfl le_rfl) at_ stored (fun v2 at2 => by
          cases Option.some.inj (at1.symm.trans at2)
          exact argued fun z1 hit => each z1 (List.mem_cons_of_mem _ hit)) as x1 ⟨o1,down⟩
      go o1.push_runs (t := .Expression site f1) ⟨h,at_,each _ List.mem_cons_self⟩ as w1 more
      exact returns rfl ⟨more,down⟩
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
      refine via (fun y => Went g P n b (d+1) e (u+1) x y) ?_ fun x1 one => ?_
      · cases args with
        | none =>
          exact returns rfl ⟨next.less le_rfl (Nat.le_succ b) le_rfl le_rfl le_rfl,le_rfl⟩
        | some args =>
          dsimp only
          obtain ⟨v1,at1,same⟩ := Option.map_eq_some_iff.mp list
          subst same
          have stored : args.val < g.rows.val.length := (List.getElem?_eq_some_iff.mp at1).choose
          obtain ⟨y,run,ok⟩ := finishes (rows_runs (x := {x with nodes := t}) next at_ stored
            (fun v2 at2 => by
              cases Option.some.inj (at1.symm.trans at2)
              exact argued fun z1 hit =>
                each z1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))))
          exact returns run ⟨ok.going,ok.down⟩
      · obtain ⟨y,run,two⟩ := finishes (dotted_runs z one.going at_ low inner1)
        exact returns run (one.trans two)
    all_goals
      dsimp only
      go last.push_runs (t := .Children site i 0#usize) ⟨_,at_,whole⟩ as w1 more
      exact returns rfl ⟨more,le_rfl⟩

private theorem refused_loop (z : Walked p g s f map a P) (o : Going g P n b d e u x)
    (at_ : site.val < g.bodies.val.length) (low : Stored g i)
    {r : exposure.crossing.Path} (read : x.paths.paths.val[j.val]? = some r) :
    ∀ N (v : Usize), r.checks.val.length - v.val < N →
      exposure.checks.Walk.refused_loop v x g a site i j ⦃ o => Reported g o ⦄ := by
  intro N
  induction N with
  | zero => intro v bad; omega
  | succ N ih =>
    intro v fuel
    have here : exposure.crossing.Crossings.check x.paths j v = .ok r.checks.val[v.val]? := by
      have path : exposure.crossing.Crossings.path x.paths j = .ok r := by
        simp [exposure.crossing.Crossings.path,fetch,read]
      unfold exposure.crossing.Crossings.check
      rw [path,bind_ok]
      simp only [fetch,deref_val,bind_ok]
      cases r.checks.val[v.val]? <;> rfl
    rw [exposure.checks.Walk.refused_loop.eq_def,here,bind_ok]
    cases found : r.checks.val[v.val]? with
    | none => exact returns rfl (reported_none g)
    | some v1 =>
      dsimp only
      have less := (List.getElem?_eq_some_iff.mp found).choose
      have picked := (o.paths.base.paths r (List.mem_of_getElem? read)).checks v1
        (List.mem_of_getElem? found)
      go denial_runs z.view.toView z.tree at_ (z.view.members ▸ picked.1) low v1.receiver true
        as o1 good
      cases o1 with
      | none =>
        simp only [lift,bind_ok]
        have top : r.checks.val.length ≤ Usize.max := by scalar_tac
        have one : (1#usize : Usize).val = 1 := rfl
        exact ih _ (by rw [RustM3.add_val _ _ (by omega)]; omega)
      | some _ => exact returns rfl good

private theorem denied_runs (z : Walked p g s f map a P) (o : Going g P n b d e u x)
    (at_ : site.val < g.bodies.val.length) (low : Stored g i)
    (inside : j.val < x.paths.paths.val.length) :
    exposure.checks.Walk.refused x g a site i j ⦃ o => Reported g o ⦄ :=
  refused_loop z o at_ low (List.getElem?_eq_getElem inside) _ _ (Nat.lt_succ_self _)

/-- What one task adds without a payment of its own. -/
private theorem tasks_runs (z : Walked p g s f map a P)
    (o : Going g P (n+1) (b+1) (d+1) (e+1) (u+2) x) (held : Tasked g t) :
    katlang_kernel.exposure.checks.Walk.step x g ⟨s,f,map⟩ a t ⦃ y => Went g P n b d e u x y ⦄ := by
  have rest : Going g P n b d e (u+2) x := o.less (Nat.le_succ n) (Nat.le_succ b) (Nat.le_succ d)
    (Nat.le_succ e) le_rfl
  obtain ⟨h,held⟩ := held
  unfold katlang_kernel.exposure.checks.Walk.step
  cases t with
  | Body i1 =>
    exact enters_runs z (o.less (Nat.le_succ n) le_rfl (Nat.le_succ d) (Nat.le_succ e)
      (Nat.le_succ (u+1))) held
  | Expression site n1 =>
    exact visits_runs z (o.less le_rfl le_rfl le_rfl (Nat.le_succ e) (Nat.le_succ (u+1)))
      held.1 held.2
  | Children site n1 v1 =>
    dsimp only
    obtain ⟨at_,inner⟩ := held
    have whole := inner
    cases inner with
    | @node h _ v xs read list each block =>
      rw [(Admit.expr_iff ..).mpr read,bind_ok]
      obtain ⟨o1,run,edge⟩ := child_order list v1
      rw [run,bind_ok]
      cases o1 with
      | none => exact returns rfl ⟨rest.less le_rfl le_rfl le_rfl le_rfl (by omega),le_rfl⟩
      | some c1 =>
        obtain ⟨next,pos⟩ := c1
        simp only [uncurry_apply_pair,lift,bind_ok]
        have mem := List.mem_of_getElem? edge.symm
        have low : Nested g h (.inr next) := by
          have := each _ mem
          cases pos <;> exact this
        go rest.push_runs (u := u+1)
          (t := .Children site n1 (core.num.Usize.saturating_add v1 1#usize)) ⟨_,at_,whole⟩
          as w1 r1
        go r1.push_runs (t := .Expression site next) ⟨h,at_,low⟩ as w2 r2
        exact returns rfl ⟨r2,le_rfl⟩
  | Opening site n1 =>
    dsimp only
    obtain ⟨at_,inner⟩ := held
    go level_runs z.view.ground (z.view.count ▸ at_) as l1 _
    refine via (fun _ => True) (by quick) fun view _ => ?_
    go follow_runs z.view z.ends z.few z.cap o.paths inner.finite view true
      as ⟨j1,c1⟩ ⟨low,ok,on⟩
    simp only [uncurry_apply_pair]
    have next := ((o.less (n' := n) (b' := b) (d' := d+1) (e' := e+1) (u' := u) (Nat.le_succ n)
      (Nat.le_succ b) le_rfl le_rfl (by omega)).path ok on.left)
    go denied_runs (x := {x with paths := c1}) z next.going at_ inner.low_node low as issue good
    obtain ⟨y,run,last⟩ := finishes (note_runs (x := {x with paths := c1}) next.going good)
    exact returns run (next.trans last)

/-- The loop returns from every state with enough room, and it denies only
stored reads. -/
theorem walks_runs (z : Walked p g s f map a P) : ∀ N (x : exposure.checks.Walk),
    left x.paths.clock < N → Going g P 0 0 0 0 0 x →
      katlang_kernel.exposure.checks.Exposure.check_loop a.complete a.members a.provisional a.rows
        a.levels a.solved g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f map x
          ⦃ v _ => ∀ y ∈ v.val, Stored g y.read ⦄ := by
  intro N
  induction N with
  | zero => intro x bad; omega
  | succ N ih =>
    intro x fuel o
    rw [katlang_kernel.exposure.checks.Exposure.check_loop.eq_def]
    obtain ⟨c,pile,room⟩ := o.work
    go pile.pop_runs as ⟨t,w⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases t with
    | none => exact returns rfl o.reads
    | some t =>
      obtain ⟨held,c1,same,rest⟩ := each t rfl
      dsimp only
      go spend_runs x.paths.clock as ⟨b1,m1⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      split
      · next paid =>
        have less := less paid
        have popped : Going g P 0 0 0 0 0 {x with work := w} := o.task ⟨c1,rest,by omega⟩
        have start := (popped.paid (m := m1) (k := 1) (by dsimp only; omega)).going
        go tasks_runs (n := 0) (b := 0) (d := 0) (e := 0) (u := 0) z start held as y ⟨next,down⟩
        dsimp only at down
        exact ih y (by omega) next
      · exact returns rfl o.reads

end RustM4.Configured.SourceCollecting.Checker
