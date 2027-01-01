import Proofs.M4.SourceScheduledReadingsEnters

/-! One read of the walk. A delayed clause follows the receivers of a read one
by one, and every stride takes one of them. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open exposure.checks (Task Denied Walk)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Walk} {P m k l q h u r n b d e c M : Nat}
  {site from_ : graph.Instance} {i outer receiver : graph.Node} {w : walk.Pending graph.Node}

/-- The owners of the requirements, unless the walk never enters one. -/
def Owned (g : graph.Graph) (a : exposure.Exposure) (x : Walk) : Prop :=
  x.paths.limit.val = 0 ∨ Owners g a

theorem note_runs (o : Going g P n b (d+1) e x) {t : Option Denied} (ok : Reported g t) :
    Walk.note x t ⦃ y => Going g P n b d e y ∧ y.work = x.work ∧ y.paths = x.paths ⦄ := by
  unfold Walk.note
  cases t with
  | none => exact returns rfl ⟨o.less le_rfl le_rfl (Nat.le_succ d) le_rfl,rfl,rfl⟩
  | some v =>
    dsimp only
    have room := o.denied
    obtain ⟨vs,push,all⟩ := RustM2.push x.denied v (by omega)
    rw [push,bind_ok]
    refine returns rfl ⟨⟨o.bodies,o.nodes,o.bundles,o.targets,?_,fun z hit => ?_,o.paths⟩,rfl,rfl⟩
    · dsimp only
      rw [all,List.length_append,List.length_singleton]
      omega
    · have hit : z ∈ x.denied.val ++ [v] := all ▸ hit
      rcases List.mem_append.mp hit with hit | hit
      · exact o.reads z hit
      · cases List.mem_singleton.mp hit
        exact ok v rfl

/-- Nothing but the paths has moved. -/
structure Along (g : graph.Graph) (P n b d e : Nat) (x y : Walk) : Prop where
  going : Going g P n b d e y
  work : y.work = x.work
  on : Onward x.paths y.paths

theorem Along.trans {z : Walk} {n' b' d' e' : Nat} (one : Along g P n' b' d' e' x y)
    (two : Along g P n b d e y z) : Along g P n b d e x z :=
  ⟨two.going,two.work.trans one.work,one.on.trans two.on⟩

theorem Along.refl (o : Going g P n b d e x) : Along g P n b d e x x := ⟨o,rfl,.refl _⟩

theorem Along.owned (one : Along g P n b d e x y) (own : Owned g a x) : Owned g a y := by
  unfold Owned at own ⊢
  rw [one.on.limit]
  exact own

private theorem stride_runs (z : Walked p g s f map a P m l q) (o : Going g P n b d e x)
    (own : Owned g a x) (at_ : site.val < g.bodies.val.length)
    (inside : from_.val < p.bodies.val.length) (pile : Pile (Stored g) M c w) :
    Walk.stride x g ⟨s,f,map⟩ a site from_ w ⦃ v y t => Reported g v.2 ∧ Placed p v.1 ∧
      Along g P n b d e x y ∧ (v.1 = none ∨ ∃ j, c = j+1 ∧ Pile (Stored g) M j t) ⦄ := by
  have still := Along.refl o
  unfold Walk.stride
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
      go place_runs z.view z.ends z.few z.cap o.paths own inside .Fixed as ⟨r1,c1⟩ ⟨placed,ok,on⟩
      simp only [uncurry_apply_pair]
      have next : Along g P n b d e x {x with paths := c1} := ⟨o.path ok,rfl,on⟩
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
          go usable_runs z.view ok (found m1 rfl) .Fixed as b1 _
          split
          · go denial_runs z.view.toView z.tree at_ (found m1 rfl) low receiver false as issue good
            split
            · exact returns rfl ⟨good,placed_none p,next,.inl rfl⟩
            · go z.view.property (found m1 rfl) as v1 ⟨low1,_⟩
              exact returns rfl ⟨reported_none g,placed_some low1,next,.inr ⟨j,same,rest⟩⟩
          · exact returns rfl ⟨reported_none g,placed_none p,next,.inl rfl⟩
    all_goals exact returns rfl ⟨reported_none g,placed_none p,still,.inl rfl⟩

private theorem waiting_loop (z : Walked p g s f map a P m l q)
    (at_ : site.val < g.bodies.val.length) : ∀ c (v : Option graph.Instance) (x : Walk)
      (w : walk.Pending graph.Node) (t : Option Denied), Going g P n b d e x → Owned g a x →
        Placed p v → Pile (Stored g) M c w → Reported g t →
          Walk.waiting_loop v x g s f map a site w t ⦃ y _ t' => Reported g t' ∧
            Along g P n b d e x y ⦄ := by
  have stop : ∀ (x : Walk) (w : walk.Pending graph.Node) (t : Option Denied),
      Walk.waiting_loop none x g s f map a site w t = .ok (x,w,t) := by
    intro x w t
    rw [Walk.waiting_loop.eq_def]
  intro c
  induction c with
  | zero =>
    intro v x w t o own placed pile ok
    cases v with
    | none => exact returns (stop x w t) ⟨ok,.refl o⟩
    | some from_ =>
      rw [Walk.waiting_loop.eq_def]
      dsimp only
      go stride_runs z o own at_ (placed from_ rfl) pile as ⟨⟨next,found⟩,y,w1⟩ ⟨good,_,on,last⟩
      simp only [uncurry_apply_pair]
      rcases last with same | ⟨j,bad,_⟩
      · dsimp only at same
        subst same
        exact returns (stop y w1 found) ⟨good,on⟩
      · omega
  | succ c ih =>
    intro v x w t o own placed pile ok
    cases v with
    | none => exact returns (stop x w t) ⟨ok,.refl o⟩
    | some from_ =>
      rw [Walk.waiting_loop.eq_def]
      dsimp only
      go stride_runs z o own at_ (placed from_ rfl) pile as ⟨⟨next,found⟩,y,w1⟩
        ⟨good,placed1,on,last⟩
      simp only [uncurry_apply_pair]
      rcases last with same | ⟨j,eq,rest⟩
      · dsimp only at same
        subst same
        exact returns (stop y w1 found) ⟨good,on⟩
      · obtain rfl : c = j := by omega
        obtain ⟨⟨y1,w2,t1⟩,run,good1,on1⟩ :=
          finishes (ih next y w1 found on.going (on.owned own) placed1 rest good)
        exact returns run ⟨good1,on.trans on1⟩

theorem waiting_runs (z : Walked p g s f map a P m l q) (o : Going g P n b (d+1) e x)
    (own : Owned g a x) (at_ : site.val < g.bodies.val.length) (low : Stored g i)
    (pile : Pile (Stored g) M c w) :
    Walk.waiting x g ⟨s,f,map⟩ a site i w ⦃ y _ => Along g P n b d e x y ⦄ := by
  unfold Walk.waiting
  go denoted_runs z.view low as v placed
  dsimp only
  go waiting_loop z at_ c v x w none o own placed pile (reported_none g) as ⟨y,w1,t⟩ ⟨good,on⟩
  simp only [uncurry_apply_pair]
  go note_runs on.going good as y1 ⟨o1,same,same1⟩
  exact returns rfl ⟨o1,same.trans on.work,by rw [same1]; exact on.on⟩

end RustM4.Configured.SourceScheduledReadings
