import Proofs.M4.SourceSelectingLocal

/-! The choice of a region. Its components are classified together, and it
adds one refusal, or one for each of its rejected components. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P n i : Nat} {r q z : signature.rounds.Reading}
  {m u v : budget.Meter} {c d e : signature.Selection} {p : signature.components.Partition}
  {xs ks : List Key}

/-- One refusal is added. -/
private theorem decline_runs (ok : Live g s f t R c.system M N P m r) {ks ls : Slice Key}
    (one : ∀ k ∈ ks.val, k.val < c.system.equations.val.length)
    (two : ∀ k ∈ ls.val, k.val < c.system.equations.val.length)
    (short : ks.val.length ≤ c.system.equations.val.length) (o : signature.Outcome)
    (room : c.refusals.val.length < Usize.max) :
    signature.select.Selection.decline c ks ls o ⦃ d => Turned M N P g c m 1 d g r m ⦄ := by
  unfold signature.select.Selection.decline
  step with copy_runs as ⟨v,same⟩
  step with copy_runs as ⟨w,other⟩
  obtain ⟨z,push,grown⟩ := RustM2.push c.refusals ({equations := v,links := w,outcome := o} : signature.Refusal)
    room
  rw [push,bind_ok]
  refine returns rfl ⟨ok.stays (.refl m) ok.cells,rfl,rfl,fun ok => ok,by simp [grown],?_⟩
  intro old x mem
  rw [grown,List.mem_append,List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact old x mem
  · refine ⟨fun k here => ?_,by dsimp only; rw [same]; exact short⟩
    rcases List.mem_append.mp here with here | here
    · exact one k (same ▸ here)
    · exact two k (other ▸ here)

private theorem member_keys (parted : Parted xs p) (good : Keys y xs) {j : Nat} {w : alloc.vec.Vec Key}
    (read : p.groups.val[j]? = some w) : Keys y w.val := by
  have mem := List.mem_of_getElem? read
  refine ⟨?_,fun k h => good.low k (parted.member mem k h)⟩
  have once := joined_once parted good.once
  unfold joined at once
  exact (List.nodup_flatten.mp once).1 _ (List.mem_map.mpr ⟨w,mem,rfl⟩)

/-- Each rejected component gets its own refusal. -/
private theorem refuse_loop_runs (parted : Parted xs p) : ∀ (zs : List (Usize × signature.Outcome))
    (it : Iter (Usize × signature.Outcome)) (c : signature.Selection), Rest it zs → Keys c.system xs →
      Live g s f t R c.system M N P m r → c.refusals.val.length + zs.length ≤ Usize.max →
      signature.select.Selection.refuse_separately_loop it c p
        ⦃ d => Turned M N P g c m zs.length d g r m ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it c rest good ok room
    rw [signature.select.Selection.refuse_separately_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl (.searched (ok.stays (.refl m) ok.cells))
  | cons z zs ih =>
    intro it c rest good ok room
    obtain ⟨it',next,rest'⟩ := more rest
    obtain ⟨j,o⟩ := z
    simp only [List.length_cons] at room ⊢
    rw [signature.select.Selection.refuse_separately_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
    have step : ∀ d, Turned M N P g c m 1 d g r m →
        signature.select.Selection.refuse_separately_loop it' d p
          ⦃ e => Turned M N P g c m (zs.length + 1) e g r m ⦄ := by
      intro d done
      have same := done.system
      have few := done.few
      refine WP.spec_mono (ih it' d rest' (same ▸ good) (same ▸ ok) (by omega)) ?_
      intro e last
      exact (done.trans last).more (by omega)
    cases read : p.groups.val[j.val]? with
    | none =>
      refine WP.spec_mono (ih it' c rest' good ok (by omega)) ?_
      intro e last
      exact last.more (by omega)
    | some w =>
      have here := member_keys parted good read
      dsimp only
      refine via (fun _ => True) (by cases o <;> exact returns rfl trivial) fun b _ => ?_
      split
      · simp only [lift,bind_ok]
        step with decline_runs ok (ks := alloc.vec.Vec.deref w)
          (ls := Array.to_slice (Std.Array.empty signature.Key)) (by simpa using here.low)
          (fun _ mem => absurd mem List.not_mem_nil) (by simpa using here.few) o (by omega) as ⟨d,done⟩
        exact step d done
      · step with here.domain ok.room (xs := alloc.vec.Vec.deref w) (by simp) as ⟨z,dom,same,links⟩
        step with decline_runs ok (ks := alloc.vec.Vec.deref w) (ls := alloc.vec.Vec.deref z.links)
          (by simpa using here.low) (by simpa using fun k mem => here.low k (links.subset mem))
          (by simpa using here.few) o (by omega)
          as ⟨d,done⟩
        exact step d done

private theorem refuse_runs (parted : Parted xs p) (good : Keys c.system xs)
    (ok : Live g s f t R c.system M N P m r) (a : Region)
    (room : c.refusals.val.length + a.rejected.val.length ≤ Usize.max) :
    signature.select.Selection.refuse_separately c p a
      ⦃ d => Turned M N P g c m (1 + a.rejected.val.length) d g r m ⦄ := by
  unfold signature.select.Selection.refuse_separately
  simp only [core.slice.Slice.iter,bind_ok]
  refine WP.spec_mono (refuse_loop_runs parted a.rejected.val ⟨alloc.vec.Vec.deref a.rejected,0⟩ c
    (by simpa using rest_start (alloc.vec.Vec.deref a.rejected)) good ok room) ?_
  intro d done
  exact done.more (by omega)

private theorem crowded_loop_runs (parted : Parted xs p) (good : Keys c.system xs)
    (room : Space g c.system M N P) : ∀ (ys : List Usize) (it : Cursor Usize), Rest it.iter ys →
      it.count.val + ys.length ≤ Usize.max →
      signature.select.Selection.crowded_loop it c p ⦃ _o => True ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro it rest count
    rw [signature.select.Selection.crowded_loop.eq_def,last rest,bind_ok]
    exact returns rfl trivial
  | cons x ys ih =>
    intro it rest count
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    rw [signature.select.Selection.crowded_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
    cases read : p.groups.val[x.val]? with
    | none => exact ih it' rest' (by omega)
    | some w =>
      dsimp only
      step with (member_keys parted good read).domain room (xs := alloc.vec.Vec.deref w) (by simp) as ⟨z,_⟩
      split
      · exact returns rfl trivial
      · exact ih it' rest' (by omega)

/-- Some components of a region are classified together. -/
private theorem region_runs (ok : Live g s f t R c.system M N P m r) (parted : Parted xs p)
    (good : Keys c.system xs) {parts : Slice Usize} (up : (parts.val.map UScalar.val).Pairwise (· < ·)) :
    signature.select.Selection.region c g s r p parts m ⦃ v d h q u => d = c ∧
      Solved M N P c.system g m h q u ∧ Stocked h v.chosen.val ⦄ := by
  have few : xs.length ≤ Usize.max := by have := good.few; have := ok.room.keys; omega
  have inside : ∀ {ys : List Key}, ys.Sublist (joined p.groups.val) → Keys c.system ys := fun sub =>
    Keys.sub ⟨joined_once parted good.once,joined_low parted good.low⟩ sub
  have part : ∀ until', signature.select.union p parts until' ⦃ w => Keys c.system w.val ⦄ := fun until' =>
    WP.spec_mono (union_runs parted few up until') fun w sub => inside sub
  unfold signature.select.Selection.region
  have crowd : signature.select.Selection.crowded c p parts ⦃ _o => True ⦄ := by
    unfold signature.select.Selection.crowded
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
    exact crowded_loop_runs parted good ok.room parts.val ⟨⟨parts,0⟩,0#usize⟩ (by simpa using rest_start parts)
      (by simp)
  step with crowd as ⟨o⟩
  cases o with
  | none =>
    dsimp only
    step with part as ⟨w,keys⟩
    step with keys.domain ok.room (xs := alloc.vec.Vec.deref w) (by simp) as ⟨d,dom,same,links⟩
    step with search_runs ok dom (same ▸ links) as ⟨v,h,q,u,solved,stored⟩
    exact ⟨solved,stored⟩
  | some o =>
    obtain ⟨last,many⟩ := o
    simp only [uncurry_apply_pair]
    step with part as ⟨w,keys⟩
    step with keys.domain ok.room (xs := alloc.vec.Vec.deref w) (by simp) as ⟨d,dom,same,links⟩
    step with search_runs ok dom (same ▸ links) as ⟨v,h,q,u,solved,stored⟩
    have next := ok.next solved
    refine via (fun a => a.1 = h ∧ a.2.1 = q ∧ a.2.2.1 = u) ?_ ?_
    · cases v.failure with
      | none => exact returns (x := (h,q,u,_,_)) rfl ⟨rfl,rfl,rfl⟩
      | some e => cases e <;> simp only [bind_ok] <;> exact returns (x := (h,q,u,_,_)) rfl ⟨rfl,rfl,rfl⟩
    rintro ⟨h',q',u',o',b⟩ ⟨one,two,three⟩
    simp only at one two three
    subst one two three
    simp only [uncurry_apply_pair]
    split
    · exact returns rfl ⟨rfl,solved,stored⟩
    · step with stop_later as ⟨u2,later,_⟩
      exact ⟨solved.trans (next.stays later next.cells),stored⟩

private theorem independent_runs (a : Region) : signature.regions.Region.independent a ⦃ _o => True ⦄ := by
  have loop : ∀ (ys : List (Usize × signature.Outcome)) (it : Iter (Usize × signature.Outcome)) b₁ b₂ b₃ b₄,
      Rest it ys → signature.regions.Region.independent_loop it b₁ b₂ b₃ b₄ ⦃ _o => True ⦄ := by
    intro ys
    induction ys with
    | nil =>
      intro it b₁ b₂ b₃ b₄ rest
      rw [signature.regions.Region.independent_loop.eq_def,exhausted rest,bind_ok]
      exact returns rfl trivial
    | cons x ys ih =>
      intro it b₁ b₂ b₃ b₄ rest
      obtain ⟨it',next,rest'⟩ := more rest
      obtain ⟨j,o⟩ := x
      rw [signature.regions.Region.independent_loop.eq_def,next,bind_ok]
      simp only [uncurry_apply_pair]
      cases o <;> exact ih it' _ _ _ _ rest'
  unfold signature.regions.Region.independent
  split
  · dsimp only
    split
    · exact returns rfl trivial
    · simp only [core.slice.Slice.iter,bind_ok]
      refine via _ (loop a.rejected.val ⟨alloc.vec.Vec.deref a.rejected,0⟩ _ _ _ _
        (by simpa using rest_start (alloc.vec.Vec.deref a.rejected))) ?_
      rintro ⟨b₁,b₂,b₃,b₄⟩ _
      simp only [uncurry_apply_pair]
      repeat' first | exact returns rfl trivial | split
  · exact returns rfl trivial

/-- The choice of one region adds at most one refusal for itself and one for each rejected component. -/
theorem joint_runs (ok : Live g s f t R c.system M N P m r) (parted : Parted xs p) (good : Keys c.system xs)
    {a : Region} (zone : Zone p.groups.val.length xs a)
    (room : c.refusals.val.length + (1 + a.rejected.val.length) ≤ Usize.max) :
    signature.select.Selection.joint c g s r p a m
      ⦃ d h q u => Turned M N P g c m (1 + a.rejected.val.length) d h q u ⦄ := by
  have keys := good.sub zone.keys
  have report := good.sub zone.report
  have few : xs.length ≤ Usize.max := by have := good.few; have := ok.room.keys; omega
  unfold signature.select.Selection.joint
  step with keys.domain ok.room (xs := alloc.vec.Vec.deref a.keys) (by simp) as ⟨whole,dom,same,links⟩
  have blank : alloc.vec.Vec.is_empty whole.links ⦃ _b => True ⦄ := returns rfl trivial
  have inside : ∀ k ∈ (alloc.vec.Vec.deref whole.links).val, k.val < c.system.equations.val.length := by
    simpa using fun k mem => keys.low k (links.subset mem)
  step with blank as ⟨b⟩
  split
  · step with refuse_runs parted good ok a (by omega) as ⟨d,done⟩
    exact done
  step with independent_runs as ⟨o⟩
  refine via (fun x => x.1 = c ∧ Solved M N P c.system g m x.2.1 x.2.2.1 x.2.2.2.1 ∧
    Stocked x.2.1 x.2.2.2.2.chosen.val) ?_ ?_
  · cases o with
    | none =>
      dsimp only
      step with region_runs ok parted good (parts := alloc.vec.Vec.deref a.open) (by simpa using zone.opened.1)
        as ⟨v,d,h,q,u,eq,solved,stored⟩
      exact ⟨eq,solved,stored⟩
    | some o => exact returns rfl ⟨rfl,ok.stays (.refl m) ok.cells,by intro x mem; simp at mem⟩
  rintro ⟨d,h,q,u,first⟩ ⟨eq,solved,stored⟩
  simp only at eq solved stored
  subst eq
  simp only [uncurry_apply_pair]
  -- What every ending does from a state after some searches.
  have refuse : ∀ h q u, Solved M N P d.system g m h q u →
      signature.select.Selection.refuse_separately d p a
        ⦃ e => Turned M N P g d m (1 + a.rejected.val.length) e h q u ⦄ := by
    intro h q u solved
    refine WP.spec_mono (refuse_runs parted good (ok.next solved) a (by omega)) ?_
    intro e done
    exact ((Turned.searched solved).trans done).more (by omega)
  have decline : ∀ h q u o, Solved M N P d.system g m h q u →
      signature.select.Selection.decline d (alloc.vec.Vec.deref a.report) (alloc.vec.Vec.deref whole.links) o
        ⦃ e => Turned M N P g d m (1 + a.rejected.val.length) e h q u ⦄ := by
    intro h q u o solved
    refine WP.spec_mono (decline_runs (ok.next solved) (by simpa using report.low) inside
      (by simpa using report.few) o (by omega)) ?_
    intro e done
    exact ((Turned.searched solved).trans done).more (by omega)
  have publish : ∀ h' q' u', Solved M N P d.system g m h' q' u' → Stocked h' first.chosen.val →
      ∀ ks : Slice Key, signature.select.Selection.publish d q' ks (alloc.vec.Vec.deref first.chosen)
        ⦃ e z => Turned M N P g d m (1 + a.rejected.val.length) e h' z u' ⦄ := by
    intro h' q' u' solved stored ks
    have next := ok.next solved
    refine WP.spec_mono (publish_runs next.cells ks (vs := alloc.vec.Vec.deref first.chosen)
      (by simpa using stored)) ?_
    rintro ⟨e,z⟩ ⟨cells,frame,size,kept⟩
    exact ((Turned.searched solved).trans (turned_answers next cells frame size kept)).more (by omega)
  have keep : ∀ h q u, Solved M N P d.system g m h q u → Turned M N P g d m (1 + a.rejected.val.length) d h q u :=
    fun h q u solved => (Turned.searched solved).more (by omega)
  have joins : ∀ until', signature.select.union p (alloc.vec.Vec.deref a.open) until' ⦃ _w => True ⦄ :=
    fun until' => WP.spec_mono (union_runs parted few (by simpa using zone.opened.1) until') fun _ _ => trivial
  have ending : ∀ (o : Option signature.Outcome) h q u, Solved M N P d.system g m h q u → Stocked h first.chosen.val →
      (match o with
        | none => do
          let keys ← signature.select.union p (alloc.vec.Vec.deref a.open) (alloc.vec.Vec.len a.open)
          let (self3,state3) ← signature.select.Selection.publish d q (alloc.vec.Vec.deref keys)
            (alloc.vec.Vec.deref first.chosen)
          Result.ok (self3,h,state3,u)
        | some o1 => match o1 with
          | .NonSettling => do
            let self3 ← signature.select.Selection.refuse_separately d p a
            Result.ok (self3,h,q,u)
          | .Ambiguous => do
            let self3 ← signature.select.Selection.decline d (alloc.vec.Vec.deref a.report)
              (alloc.vec.Vec.deref whole.links) .Ambiguous
            Result.ok (self3,h,q,u)
          | .Contradiction => do
            let self3 ← signature.select.Selection.decline d (alloc.vec.Vec.deref a.report)
              (alloc.vec.Vec.deref whole.links) .Contradiction
            Result.ok (self3,h,q,u)
          | .UngroundedOnly => do
            let self3 ← signature.select.Selection.decline d (alloc.vec.Vec.deref a.report)
              (alloc.vec.Vec.deref whole.links) .UngroundedOnly
            Result.ok (self3,h,q,u)
          | .Undetermined => do
            let self3 ← signature.select.Selection.decline d (alloc.vec.Vec.deref a.report)
              (alloc.vec.Vec.deref whole.links) .Undetermined
            Result.ok (self3,h,q,u))
        ⦃ e h q u => Turned M N P g d m (1 + a.rejected.val.length) e h q u ⦄ := by
    intro o h q u solved stored
    cases o with
    | none =>
      dsimp only
      step with joins as ⟨w⟩
      step with publish h q u solved stored (alloc.vec.Vec.deref w) as ⟨e,z,done⟩
      exact done
    | some o =>
      cases o <;> dsimp only <;> first
        | (step with refuse h q u solved as ⟨e,done⟩; exact done)
        | (step with decline h q u _ solved as ⟨e,done⟩; exact done)
  cases u.failure with
  | some e =>
    simp only [Option.isSome_some,ite_true]
    exact returns rfl (keep h q u solved)
  | none =>
  simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
  split
  · refine via (fun _ => True) ?_ ?_
    · cases first.failure with
      | none => exact returns rfl trivial
      | some o => cases o <;> simp only [bind_ok] <;> exact returns rfl trivial
    rintro ⟨failure,b2⟩ _
    simp only [uncurry_apply_pair]
    split
    · step with region_runs (ok.next solved) parted good (parts := alloc.vec.Vec.deref a.cone)
        (by simpa using zone.cone.1) as ⟨second,d2,h2,q2,u2,eq,solved2,_⟩
      subst eq
      have both := solved.trans solved2
      have stored2 := stored.adds solved2.adds
      cases u2.failure with
      | some e =>
        simp only [Option.isSome_some,ite_true]
        exact returns rfl (keep h2 q2 u2 both)
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
        refine via (fun _ => True) ?_ fun o _ => ?_
        · cases second.failure <;>
            simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true] <;>
            exact returns rfl trivial
        · exact ending o h2 q2 u2 both stored2
    · exact ending failure h q u solved stored
  · exact ending first.failure h q u solved stored

end RustM4.Configured.SourceSelecting
