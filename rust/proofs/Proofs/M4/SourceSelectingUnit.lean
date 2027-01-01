import Proofs.M4.SourceSelectingJoint

/-! One unit. Its components are chosen in turn, and each rejected one goes
into at most one region. So a unit adds at most two refusals for each of its
equations. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P n i S T : Nat} {r q z : signature.rounds.Reading}
  {m u v : budget.Meter} {c d e : signature.Selection} {p : signature.components.Partition}
  {xs ks : List Key} {a : Regions}

/-- Decide a test of a known option. -/
scoped macro "tested" : tactic => `(tactic| simp only [core.option.Option.is_some,core.option.Option.is_none,
  Option.isSome_none,Option.isSome_some,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false])

theorem both {α : Type} {m : Result α} {P Q : α → Prop} (a : m ⦃ P ⦄) (b : m ⦃ Q ⦄) :
    m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨x,run,p⟩ := finishes a
  obtain ⟨y,run',q⟩ := finishes b
  cases Result.ok_injective (run.symm.trans run')
  exact returns run ⟨p,q⟩

/-- The rejected components of all regions. -/
private def rejects (v : List Region) : Nat := (v.map fun z => z.rejected.val.length).sum

private theorem rejects_write (v : alloc.vec.Vec Region) (i : Usize) {z : Region} (w : Region)
    (read : v.val[i.val]? = some z) :
    rejects (RustM3.write v i w).val + z.rejected.val.length = rejects v.val + w.rejected.val.length := by
  unfold rejects
  rw [RustM3.write_val]
  exact replaced (fun z : Region => z.rejected.val.length) v.val i.val read

private theorem spread_loop_runs : ∀ (m : Nat) (r : Regions) (i : Usize), n - i.val ≤ m →
    Linked n r.parts S T → i.val ≤ n → (∀ z ∈ r.entries.val, Zone i.val [] z) →
      signature.regions.Regions.distribute_loop r i ⦃ _v e _b =>
        rejects e.val + i.val ≤ rejects r.entries.val + n ⦄ := by
  intro m
  induction m with
  | zero =>
    intro r i few l most all
    rw [signature.regions.Regions.distribute_loop.eq_def]
    have over : ¬ i < alloc.vec.Vec.len r.parts := by
      have := l.size
      rw [UScalar.lt_equiv]
      simp; omega
    rw [ite_eq_right over]
    refine returns rfl ?_
    change rejects r.entries.val + i.val ≤ rejects r.entries.val + n
    omega
  | succ m ih =>
    intro r i few l most all
    rw [signature.regions.Regions.distribute_loop.eq_def]
    have size := l.size
    dsimp only
    split
    · rename_i less
      have low : i.val < n := by
        rw [UScalar.lt_equiv] at less
        simpa [size] using less
      have limit := r.parts.property
      have next := follows i (by omega : i.val < r.parts.val.length) limit
      step with part_runs l low as ⟨p,read⟩
      have grow : ∀ z ∈ r.entries.val, Zone (i.val+1) [] z := fun z hz => (all z hz).mono (Nat.le_succ _)
      refine via (fun e : alloc.vec.Vec Region => rejects e.val ≤ rejects r.entries.val + 1 ∧
        ∀ z ∈ e.val, Zone (i.val+1) [] z) ?_ ?_
      · cases p.region with
        | none => exact returns rfl ⟨by omega,grow⟩
        | some id =>
          simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
          cases slot : r.entries.val[id.val]? with
          | none =>
            simp only [RustM3.Slots.untouched]
            exact returns rfl ⟨by omega,grow⟩
          | some z =>
            have old := all z (List.mem_of_getElem? slot)
            have cone := old.cone.few
            have opened := old.opened.few
            have rejected := old.rejected.few
            simp only [List.length_map] at cone opened rejected
            obtain ⟨w1,push1,grown1⟩ := RustM2.push z.cone i (by omega)
            obtain ⟨w2,push2,grown2⟩ := RustM2.push z.open i (by omega)
            have cone' : Climbing (i.val+1) (w1.val.map UScalar.val) := by
              rw [grown1,List.map_append]; exact old.cone.more
            have opened' : Climbing (i.val+1) (w2.val.map UScalar.val) := by
              rw [grown2,List.map_append]; exact old.opened.more
            have later : ∀ x : Region, x.rejected.val.length ≤ z.rejected.val.length + 1 → Zone (i.val+1) [] x →
                rejects (RustM3.write r.entries id x).val ≤ rejects r.entries.val + 1 ∧
                ∀ z ∈ (RustM3.write r.entries id x).val, Zone (i.val+1) [] z := fun x few new =>
              ⟨by have := rejects_write r.entries id x slot; omega,
                written_all (P := Zone (i.val+1) []) (fun z hz => (all z hz).mono (Nat.le_succ _)) new⟩
            simp only [push1,bind_ok]
            cases p.outcome with
            | Selected b =>
              cases b
              · simp only [Bool.false_eq_true,ite_false]
                exact returns rfl (later _ (Nat.le_succ _) ⟨cone',old.opened.mono (Nat.le_succ _),
                  old.rejected.mono (Nat.le_succ _),old.keys,old.report⟩)
              · simp only [ite_true]
                exact returns rfl (later _ (Nat.le_succ _) ⟨cone',old.opened.mono (Nat.le_succ _),
                  old.rejected.mono (Nat.le_succ _),old.keys,old.report⟩)
            | Refused a b =>
              obtain ⟨w3,push3,grown3⟩ := RustM2.push z.rejected (i,a) (by omega)
              have rejected' : Climbing (i.val+1) (w3.val.map fun x => x.1.val) := by
                rw [grown3,List.map_append]; exact old.rejected.more
              have one : w3.val.length ≤ z.rejected.val.length + 1 := by rw [grown3]; simp
              cases z.grounded_product <;>
                simp only [push2,push3,Bool.false_eq_true,ite_false,ite_true,bind_ok] <;>
                exact returns rfl (later _ one ⟨cone',opened',rejected',old.keys,old.report⟩)
            | Blocked b =>
              cases z.passive_readers <;>
                simp only [push2,Bool.false_eq_true,ite_false,ite_true,bind_ok] <;>
                exact returns rfl (later _ (Nat.le_succ _) ⟨cone',opened',
                  old.rejected.mono (Nat.le_succ _),old.keys,old.report⟩)
      · rintro e ⟨few1,all'⟩
        simp only [lift,bind_ok]
        refine WP.spec_mono (ih {r with entries := e} (core.num.Usize.saturating_add i 1#usize) (by omega) l
          (by omega) (by rw [next]; exact all')) ?_
        rintro ⟨v,e',b⟩ few2
        rw [next] at few2
        change rejects e'.val + (i.val+1) ≤ rejects e.val + n at few2
        change rejects e'.val + i.val ≤ rejects r.entries.val + n
        omega
    · refine returns rfl ?_
      change rejects r.entries.val + i.val ≤ rejects r.entries.val + n
      omega

private theorem placed_rejects {ks : List Key} {g : Partition} (h : Parted ks g)
    (l : Linked g.groups.val.length a.parts S T) {xs : List Key} (room : xs.length < Usize.max)
    (all : ∀ z ∈ a.entries.val, Zone n xs z) (k : Key) :
    signature.regions.Regions.place a g k ⦃ z => rejects z.entries.val = rejects a.entries.val ⦄ := by
  unfold signature.regions.Regions.place
  step with parent_runs h k as ⟨o,inside⟩
  cases o with
  | none => exact returns rfl rfl
  | some i =>
    dsimp only
    step with part_runs l (inside i rfl) as ⟨p,read⟩
    cases p.region with
    | none => exact returns rfl rfl
    | some id =>
      dsimp only
      refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun own _ => ?_
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
      cases slot : a.entries.val[id.val]? with
      | none =>
        simp only [RustM3.Slots.untouched]
        exact returns rfl rfl
      | some z =>
        have old := all z (List.mem_of_getElem? slot)
        have keys := old.keys.length_le
        have report := old.report.length_le
        obtain ⟨w1,push1,_⟩ := RustM2.push z.keys k (by omega)
        obtain ⟨w2,push2,_⟩ := RustM2.push z.report k (by omega)
        have same : ∀ x : Region, x.rejected = z.rejected →
            rejects (RustM3.write a.entries id x).val = rejects a.entries.val := by
          intro x eq
          have := rejects_write a.entries id x slot
          rw [eq] at this
          omega
        simp only [push1,bind_ok]
        split
        · simp only [push2,bind_ok]
          exact returns rfl (same _ rfl)
        · exact returns rfl (same _ rfl)

private theorem gathered_rejects {ks : List Key} {g : Partition} (h : Parted ks g) : ∀ (ys : List Key)
    (it : Iter Key) (r : Regions) (xs : List Key), Rest it ys → Linked g.groups.val.length r.parts S T →
      xs.length + ys.length ≤ Usize.max → (∀ z ∈ r.entries.val, Zone n xs z) →
      signature.regions.Regions.collect_loop it r g ⦃ z => rejects z.entries.val = rejects r.entries.val ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro it r xs rest l room all
    rw [signature.regions.Regions.collect_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons y ys ih =>
    intro it r xs rest l room all
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room
    rw [signature.regions.Regions.collect_loop.eq_def,next,bind_ok]
    step with both (place_runs h l (by omega) all y) (placed_rejects h l (by omega) all y)
      as ⟨r1,parts,_,all1,same⟩
    refine WP.spec_mono (ih it' r1 (xs ++ [y]) rest' (by rw [parts]; exact l) (by simp; omega) all1) ?_
    intro z eq
    exact eq.trans same

/-- Each component goes into at most one region. -/
theorem rejected_runs (parted : Parted ks p) (l : Linked p.groups.val.length a.parts S T)
    (room : S + T + 1 ≤ Usize.max) (blank : a.entries.val = []) (xs : Slice Key) :
    signature.regions.Regions.collect a p xs ⦃ z =>
      (z.entries.val.map fun z => z.rejected.val.length).sum ≤ p.groups.val.length ⦄ := by
  unfold signature.regions.Regions.collect
  split
  · step with cones_runs l as ⟨r1,l1,same1,_⟩
    step with assembled_runs l1 room (by rw [same1]; exact blank) as ⟨r2,l2,few,bare⟩
    have none : rejects r2.entries.val = 0 := by
      unfold rejects
      rw [List.sum_eq_zero]
      intro x mem
      obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
      rw [(bare z here).2.2.2.2]
      rfl
    have spread : signature.regions.Regions.distribute r2 ⦃ z => rejects z.entries.val ≤ p.groups.val.length ⦄ := by
      unfold signature.regions.Regions.distribute
      step with spread_loop_runs p.groups.val.length r2 0#usize (by omega) l2 (by simp)
        (fun z hz => (bare z hz).zone) as ⟨v,e,b,few⟩
      simpa [none] using few
    step with both (distribute_runs l2 bare) spread as ⟨r3,l3,same3,all,few3⟩
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine WP.spec_mono (gathered_rejects parted xs.val ⟨xs,0⟩ r3 [] (by simpa using rest_start xs) l3
      (by simp) all) ?_
    intro z eq
    unfold rejects at eq few3
    rw [eq]
    exact few3
  · exact returns rfl (by simp [blank])

private theorem passive_runs (fits : Fit g y) {ks : Slice Key} (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) :
    signature.select.passive y ks ⦃ _b => True ⦄ := by
  have loop : ∀ (rs : List signature.Read) (k : Key) (v : alloc.vec.Vec signature.Read) (i : Usize),
      v.val.drop i.val = rs → signature.select.passive_loop k v i ⦃ _b => True ⦄ := by
    intro rs
    induction rs with
    | nil =>
      intro k v i rest
      have out : v.val[i.val]? = none := by
        rw [List.getElem?_eq_none_iff]
        have := congrArg List.length rest
        simp only [List.length_drop,List.length_nil] at this
        omega
      rw [signature.select.passive_loop.eq_def]
      simp only [deref_val,fetch,out,bind_ok]
      exact returns rfl trivial
    | cons x rs ih =>
      intro k v i rest
      have here : v.val[i.val]? = some x := by
        have := congrArg (fun l => l[0]?) rest
        simpa using this
      have next := follows i (List.getElem?_eq_some_iff.mp here).1 v.property
      have rest' : v.val.drop (core.num.Usize.saturating_add i 1#usize).val = rs := by
        rw [next,←List.tail_drop,rest]; rfl
      rw [signature.select.passive_loop.eq_def]
      simp only [deref_val,fetch,here,bind_ok,lift]
      cases x.guard with
      | some q =>
        tested
        exact returns rfl trivial
      | none =>
        tested
        refine via (fun _ => True) ?_ ?_
        · cases x.target with
          | External ps => exact returns rfl trivial
          | Equation q =>
            dsimp only
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun _ _ => returns rfl trivial
        rintro ⟨k1,b1⟩ _
        simp only [uncurry_apply_pair]
        split
        · exact returns rfl trivial
        · exact ih k1 v _ rest'
  unfold signature.select.passive
  dsimp only
  split
  · exact returns rfl trivial
  · simp only [fetch,bind_ok]
    cases read : ks.val[(0#usize).val]? with
    | none => exact returns rfl trivial
    | some k =>
      dsimp only
      step with equation_fit fits (low k (List.mem_of_getElem? read)) as ⟨e,_⟩
      split
      · exact returns rfl trivial
      · exact loop _ k e.reads 0#usize rfl

/-- The components of a unit are chosen in turn. -/
private theorem parts_loop_runs (parted : Parted xs p) (alone : xs.Nodup) : ∀ (b : Nat) (c : signature.Selection)
    (g : graph.Graph) (r : signature.rounds.Reading) (m : budget.Meter) (a : Regions) (i : Usize),
      p.groups.val.length - i.val = b → Keys c.system xs → Live g s f t R c.system M N P m r →
      Linked p.groups.val.length a.parts S T →
      signature.select.Selection.unit_loop0 c g s r m p a i
        ⦃ d h q w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ p' a' => p' = p ∧
          Turned M N P g c m 0 d h q ⟨w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈,w₉,w₁₀⟩ ∧
          Linked p.groups.val.length a'.parts S T ∧ a'.entries = a.entries ⦄ := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro c g r m a i left good ok l
    have stay : Turned M N P g c m 0 c g r m := .searched (ok.stays (.refl m) ok.cells)
    rw [signature.select.Selection.unit_loop0.eq_def]
    cases clean : m.failure with
    | some x =>
      tested
      refine returns rfl ⟨rfl,?_,l,rfl⟩
      rw [←clean]
      exact stay
    | none =>
      tested
      simp only [fetch,deref_val,bind_ok]
      cases read : p.groups.val[i.val]? with
      | none =>
        refine returns rfl ⟨rfl,?_,l,rfl⟩
        rw [←clean]
        exact stay
      | some w =>
        have low := (List.getElem?_eq_some_iff.mp read).1
        have next := follows i low p.groups.property
        have mem := List.mem_of_getElem? read
        have here : Keys c.system w.val := by
          refine ⟨?_,fun k h => good.low k (parted.member mem k h)⟩
          have once := joined_once parted alone
          unfold joined at once
          exact (List.nodup_flatten.mp once).1 _ (List.mem_map.mpr ⟨w,mem,rfl⟩)
        dsimp only
        step with spend_runs m (alloc.vec.Vec.len w) as ⟨b1,m1,later,_⟩
        have start := ok.stays later ok.cells
        have live1 := ok.next start
        refine via (fun x => Turned M N P g c m 0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧
          Linked p.groups.val.length x.2.2.2.2.parts S T ∧ x.2.2.2.2.entries = a.entries) ?_ ?_
        · split
          · step with blocked_runs l low as ⟨b2⟩
            split
            · step with passive_runs ok.fits (ks := alloc.vec.Vec.deref w) (by simpa using here.low) as ⟨b3⟩
              step with mark_runs l low _ as ⟨a1,l1,same⟩
              exact ⟨.searched start,l1,same⟩
            · step with local_runs live1 (alloc.vec.Vec.deref w) (by simpa using here) as ⟨o,d,h,q,u,done⟩
              step with mark_runs l low _ as ⟨a1,l1,same⟩
              exact ⟨(Turned.searched start).trans done,l1,same⟩
          · exact returns rfl ⟨.searched start,l,rfl⟩
        rintro ⟨d,h,q,u,a1⟩ ⟨done,l1,same⟩
        simp only at done l1 same
        simp only [uncurry_apply_pair,lift,bind_ok]
        have system := done.system
        refine WP.spec_mono (ih (p.groups.val.length - (i.val+1)) (by omega) d h q u a1
          (core.num.Usize.saturating_add i 1#usize) (by rw [next]) (system ▸ good)
          (by rw [system]; exact ok.next done.solved) l1) ?_
        rintro ⟨e,k,z,w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈,w₉,w₁₀,p',a'⟩ ⟨eq,last,l2,same2⟩
        exact ⟨eq,done.trans last,l2,same2.trans same⟩

private theorem regions_loop_runs (parted : Parted xs p) : ∀ (zs : List Region) (it : Iter Region)
    (c : signature.Selection) (g : graph.Graph) (r : signature.rounds.Reading) (m : budget.Meter), Rest it zs →
      (∀ z ∈ zs, Zone p.groups.val.length xs z) → Keys c.system xs → Live g s f t R c.system M N P m r →
      c.refusals.val.length + (zs.length + rejects zs) ≤ Usize.max →
      signature.select.Selection.unit_loop1 it c g s r m p
        ⦃ d h q u => Turned M N P g c m (zs.length + rejects zs) d h q u ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it c g r m rest all good ok room
    rw [signature.select.Selection.unit_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl (.searched (ok.stays (.refl m) ok.cells))
  | cons z zs ih =>
    intro it c g r m rest all good ok room
    obtain ⟨it',next,rest'⟩ := more rest
    have total : rejects (z::zs) = z.rejected.val.length + rejects zs := by simp [rejects]
    simp only [List.length_cons] at room ⊢
    rw [total] at room ⊢
    have tail := fun z h => all z (List.mem_cons_of_mem _ h)
    have skip : ∀ u, Later m u → signature.select.Selection.unit_loop1 it' c g s r u p
        ⦃ d h q u => Turned M N P g c m (zs.length + 1 + (z.rejected.val.length + rejects zs)) d h q u ⦄ := by
      intro u later
      have start := ok.stays later ok.cells
      refine WP.spec_mono (ih it' c g r u rest' tail good (ok.next start) (by omega)) ?_
      rintro ⟨d,h,q,v⟩ done
      exact ((Turned.searched start).trans done).more (by omega)
    rw [signature.select.Selection.unit_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    cases m.failure with
    | some x =>
      tested
      exact skip m (.refl m)
    | none =>
      tested
      step with spend_runs m (alloc.vec.Vec.len z.keys) as ⟨b1,m1,later,_⟩
      split
      · have start := ok.stays later ok.cells
        step with joint_runs (ok.next start) parted good (all z (by simp)) (by omega) as ⟨d,h,q,u,done⟩
        have first := (Turned.searched start).trans done
        have system := first.system
        have few := first.few
        refine WP.spec_mono (ih it' d h q u rest' tail (system ▸ good) (by rw [system]; exact ok.next first.solved)
          (by omega)) ?_
        rintro ⟨e,k,z',v⟩ last
        exact (first.trans last).more (by omega)
      · exact skip m1 later

/-- One unit is chosen. -/
theorem unit_runs (ok : Live g s f t R c.system M N P m r) {keys : Slice Key} (good : Keys c.system keys.val)
    (room : c.refusals.val.length + 2 * keys.val.length ≤ Usize.max) :
    signature.select.Selection.unit c g s r keys m
      ⦃ d h q u => Turned M N P g c m (2 * keys.val.length) d h q u ⦄ := by
  have sums := ok.room.reads
  have few := good.few
  have count := ok.room.keys
  unfold signature.select.Selection.unit
  step with good.domain ok.room rfl as ⟨d,dom,same,_⟩
  simp only [lift,bind_ok]
  step with groups_runs ok.fits dom (by omega) (by rw [same]; omega) as ⟨p,parted⟩
  rw [same] at parted
  step with linked_new_runs ok.fits good.once good.low parted (by omega) as ⟨a,l,blank,_⟩
  step with parts_loop_runs parted good.once _ c g r m a 0#usize rfl good ok l
    as ⟨d1,h,q,w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈,w₉,w₁₀,p',a',eq,done,l1,same1⟩
  subst eq
  have system := done.system
  have small := parted.few
  refine via (fun z : Regions => z.entries.val.length ≤ p'.groups.val.length ∧
    (∀ e ∈ z.entries.val, Zone p'.groups.val.length keys.val e) ∧ rejects z.entries.val ≤ p'.groups.val.length) ?_ ?_
  · cases w₉ with
    | none =>
      tested
      refine WP.spec_mono (both (gather_runs parted l1 (by omega) (by rw [same1]; exact blank) keys)
        (rejected_runs parted l1 (by omega) (by rw [same1]; exact blank) keys)) ?_
      rintro z ⟨⟨one,two⟩,three⟩
      exact ⟨one,two,three⟩
    | some x =>
      tested
      exact returns rfl ⟨by simp [same1,blank],by simp [same1,blank],by simp [same1,blank,rejects]⟩
  rintro z ⟨one,all,two⟩
  simp only [core.slice.Slice.iter,bind_ok]
  have less := done.few
  refine WP.spec_mono (regions_loop_runs parted z.entries.val ⟨alloc.vec.Vec.deref z.entries,0⟩ d1 h q _
    (by simpa using rest_start (alloc.vec.Vec.deref z.entries)) all (system ▸ good)
    (by rw [system]; exact ok.next done.solved) (by omega)) ?_
  rintro ⟨e,k,z',v⟩ last
  exact (done.trans last).more (by omega)

end RustM4.Configured.SourceSelecting
