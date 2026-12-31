import Proofs.M4.SourceReachedSettlementPaths
import Proofs.M4.SourceScheduledSettlementProviders

/-! One body refines its level of the cover, and one occurrence learns from
the finished cover. Only two flags of a reference and the table of excluded
names change there. -/

namespace RustM4.Configured.SourceReachedSettlement.Agreed

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».solve (Changes)
open katlang_kernel.«structure».agreement (Path)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {b d a n k : Nat}
  {x : «structure».agreement.Cover} {i : graph.Instance} {c : Changes}

theorem options_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length) (p : Path)
    (tight : a < Usize.max) (owed : Owed g a n c k) (room : a + (n + Heads d p) ≤ Usize.max) :
    «structure».agreement.Cover.options x g s f i p c ⦃ z w =>
      Bought g a (n + Heads d p) k z w ⦄ := by
  have blank : ∀ z : «structure».agreement.Set, Fits g.bodies.val.length z ∧ z.ids.val = [] →
      Bought g a (n + Heads d p) k z c := fun z got =>
    ⟨got.1,(owed.fewer (by simp [got.2])).wider (Nat.le_add_right ..)⟩
  have quit : (do
      let z ← «structure».agreement.Set.empty
      ok (z,c)) ⦃ z w => Bought g a (n + Heads d p) k z w ⦄ := by
    step with empty_runs g.bodies.val.length as ⟨z,fits,none_⟩
    exact blank z ⟨fits,none_⟩
  unfold «structure».agreement.Cover.options
  step with summary_runs h inside as ⟨y,_,sums⟩
  split
  case isFalse => exact quit
  split
  case isTrue => exact quit
  refine via (fun v => Spaced g v) ?_ (fun v _ => ?_)
  · cases p <;> first | ends sums.direct | ends sums.surface
  refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
  · cases v <;> ends trivial
  cases flag
  case false => exact quit
  simp only [↓reduceIte]
  cases row : y.row with
  | none => exact quit
  | some m =>
    have at_ := sums.row m row
    dsimp only
    step with reach_runs q h few cover inside at_ p tight owed room as ⟨r,w,got⟩
    step with expr_runs at_ as ⟨e,_,_⟩
    refine via (fun u : «structure».Facts × Changes × «structure».agreement.Set =>
      u.1 = f ∧ u.2.1 = w ∧ u.2.2.ids = r.ids ∧ u.2.2.seen = r.seen) ?_ ?_
    · cases e.term
      case Dot _ key _ _ _ =>
        dsimp only
        refine via (fun z : «structure».agreement.Set => z.ids = r.ids ∧ z.seen = r.seen) ?_
          (fun z same => returns rfl ⟨rfl,rfl,same⟩)
        split
        · step with runtime_runs as ⟨_,z,ids,seen⟩
          exact ⟨ids,seen⟩
        · ends ⟨rfl,rfl⟩
      all_goals ends ⟨rfl,rfl,rfl,rfl⟩
    rintro ⟨u,w',z⟩ ⟨one,two,ids,seen⟩
    dsimp only at one two ids seen
    simp only [uncurry_apply_pair,one,two]
    have next : Bought g a (n + Heads d p) k z w := ⟨got.1.same ids seen,by rw [ids]; exact got.2⟩
    step with expand_runs q h few cover p tight room next as ⟨r',v',last⟩
    exact ⟨last.1.same rfl rfl,last.2⟩

private theorem openings_loop (q : Ground g s d) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (cover : Covers g.bodies.val.length x)
    (inside : i.val < g.bodies.val.length) (tight : a < Usize.max) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (n : Nat) (c : Changes)
    (z : «structure».agreement.Set), Rest it xs → (∀ m ∈ xs, Written g m) →
    Owed g a n c k → Fits g.bodies.val.length z → a + (n + xs.length) ≤ Usize.max →
    «structure».agreement.Cover.openings_loop it x g s f i c z ⦃ z w =>
      Fits g.bodies.val.length z ∧ Owed g a (n + xs.length) w k ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it n c z pending _ owed fits _
    rw [«structure».agreement.Cover.openings_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨fits,owed⟩
  | cons m xs ih =>
    intro it n c z pending written owed fits room
    simp only [List.length_cons] at room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have at_ := written m (by simp)
    have written : ∀ m ∈ xs, Written g m := fun m hit => written m (by simp [hit])
    have rest : ∀ (c' : Changes) (z' : «structure».agreement.Set), Owed g a (n+1) c' k →
        Fits g.bodies.val.length z' →
        «structure».agreement.Cover.openings_loop next x g s f i c' z' ⦃ z w =>
          Fits g.bodies.val.length z ∧ Owed g a (n + (m :: xs).length) w k ⦄ := by
      intro c' z' owed fits
      obtain ⟨⟨u,w⟩,run,good,last⟩ := finishes (ih next (n+1) c' z' later written owed fits
        (by omega))
      exact returns run ⟨good,last.wider (by simp only [List.length_cons]; omega)⟩
    have skip := rest c z (owed.wider (Nat.le_succ n)) fits
    rw [«structure».agreement.Cover.openings_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    step with reference_runs h at_ as ⟨r,_,refers⟩
    cases res : r.open
    case Pending =>
      dsimp only
      step with reach_runs q h few cover inside at_ .Open tight owed (by simp only [Heads]; omega)
        as ⟨t,w,got⟩
      step with expand_runs q h few cover .Open tight (by simp only [Heads]; omega) got
        as ⟨t',w',got⟩
      step with include_runs fits got.1 few as ⟨_,z',good,_⟩
      exact rest w' z' (got.2.fewer (by omega)) good
    case Provider e =>
      have low : e.val < g.bodies.val.length := by
        have := refers.provider
        rwa [res] at this
      dsimp only
      step with join_runs fits few low as ⟨z',good,_⟩
      exact rest c z' (owed.wider (Nat.le_succ n)) good
    all_goals exact skip

theorem openings_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length)
    (listed : i ∈ s.order.val) (tight : a < Usize.max) (owed : Owed g a n c k)
    (room : a + (n + targets g i) ≤ Usize.max) :
    «structure».agreement.Cover.openings x g s f i c ⦃ z w =>
      Fits g.bodies.val.length z ∧ Owed g a (n + targets g i) w k ⦄ := by
  unfold «structure».agreement.Cover.openings
  step with empty_runs g.bodies.val.length as ⟨y,fits,_⟩
  step with body_runs q inside as ⟨e,read,_⟩
  obtain ⟨v,row,written⟩ := q.opens i listed e read
  have items : graph.Graph.bundle_items g e.opens = .ok (alloc.vec.Vec.deref v) := by
    simp [graph.Graph.bundle_items,fetch,deref_val,row]
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      (alloc.vec.Vec.deref v) = .ok ⟨alloc.vec.Vec.deref v,0⟩ := rfl
  have pending : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by
    simpa only [deref_val] using rest_start (alloc.vec.Vec.deref v)
  have size : targets g i = v.val.length := by simp [targets,read,row]
  rw [size] at room ⊢
  rw [items,bind_ok,start,bind_ok]
  exact openings_loop q h few cover inside tight v.val _ n c y pending written owed fits room

private theorem Covers.put (cover : Covers b x) (j : Usize)
    {v : «structure».agreement.Alternatives} (ok : Three b v) :
    Covers b ⟨RustM3.write x.levels j v⟩ := by
  intro u hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact cover u old
  · exact ok

/-- One body refines its own level. -/
theorem refine_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length)
    (listed : i ∈ s.order.val) (tight : a < Usize.max) (owed : Owed g a 0 c 0)
    (room : a + (targets g i + (d+2)) ≤ Usize.max) :
    «structure».agreement.Cover.refine x g s f i c ⦃ _b y w =>
      Covers g.bodies.val.length y ∧ Owed g a (targets g i + (d+2)) w 0 ⦄ := by
  unfold «structure».agreement.Cover.refine
  step with openings_runs q h few cover inside listed tight owed (by omega) as ⟨o,w1,fine,l1⟩
  step with options_runs q h few cover inside .Direct tight l1 (by simp only [Heads]; omega)
    as ⟨p,w2,direct⟩
  step with options_runs (k := 0) q h few cover inside .Ordinary tight
    (direct.2.fewer (Nat.zero_le _)) (by simp only [Heads]; omega) as ⟨r,w3,ordinary⟩
  have last : Owed g a (targets g i + (d+2)) w3 0 :=
    (ordinary.2.fewer (Nat.zero_le _)).wider (by simp only [Heads]; omega)
  step with place_runs q inside as ⟨e⟩
  cases e with
  | none => ends ⟨cover,last⟩
  | some j =>
    have write : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice «structure».agreement.Alternatives)
        x.levels.slice j = .ok (x.levels.val[j.val]?,x.levels.slice.set_opt j) :=
      RustM3.update _ _
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,write]
    cases get : x.levels.val[j.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      ends ⟨cover,last⟩
    | some v =>
      obtain ⟨one,two,three⟩ := cover v (List.mem_of_getElem? get)
      dsimp only
      step with include_runs three fine few as ⟨_,u1,ok1,_⟩
      step with include_runs one direct.1 few as ⟨_,u2,ok2,_⟩
      step with include_runs two ordinary.1 few as ⟨_,u3,ok3,_⟩
      have done := cover.put j (v := ⟨u2,u3,u1⟩) ⟨ok2,ok3,ok1⟩
      split
      · exact returns rfl ⟨done,last⟩
      · split <;> exact returns rfl ⟨done,last⟩

private theorem fallback_loop (q : Ground g s d) (h : Held g f) (key : graph.Name) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (e : Bool), Rest it xs →
    «structure».agreement.Set.fallback_loop it f s key e ⦃ _b => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it e pending
    rw [«structure».agreement.Set.fallback_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl trivial
  | cons i xs ih =>
    intro it e pending
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [«structure».agreement.Set.fallback_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (member_runs q i key) (fun o _ => ?_)
    split
    · exact ih next _ later
    refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
    · unfold «structure».Facts.branch_member
      exact via _ (index_runs h.branches i key) (fun _ _ => returns rfl trivial)
    · split <;> exact ih next _ later

theorem fallback_runs (q : Ground g s d) (h : Held g f) (r : «structure».agreement.Set)
    (key : graph.Name) : «structure».agreement.Set.fallback r f s key ⦃ _b => True ⦄ := by
  unfold «structure».agreement.Set.fallback
  step with iter_runs as ⟨it,rest⟩
  exact fallback_loop q h key _ it _ rest

/-- The same facts, except for two flags of references. -/
def Noticed (g : graph.Graph) (f u : «structure».Facts) : Prop :=
  Held g u ∧ u.offers = f.offers ∧ u.absent = f.absent ∧ u.summaries = f.summaries

theorem notice_runs (h : Held g f) {m : graph.Node} (low : Written g m) :
    «structure».Facts.at f m ⦃ r back => Refers g r ∧ ∀ y, Refers g y → Noticed g f (back y) ⦄ := by
  have read := List.getElem?_eq_getElem (h.references ▸ low.low : m.val < f.references.val.length)
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».Reference)
      f.references.slice m = .ok (f.references.val[m.val]?,f.references.slice.set_opt m) :=
    RustM3.update _ _
  exact returns (x := (_,fun y => {f with references := RustM3.write f.references m y}))
    (by simp [«structure».Facts.at,lift,alloc.vec.Vec.deref_mut,write,read]; rfl)
    ⟨h.refers _ (List.mem_of_getElem? read),fun y ok => ⟨h.reference ok,rfl,rfl,rfl⟩⟩

theorem edge_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length)
    {m : graph.Node} (at_ : Written g m) (tight : a < Usize.max) (owed : Owed g a n c k)
    (room : a + (n + (d+1)) ≤ Usize.max) :
    «structure».agreement.Cover.edge x g s f i m c ⦃ _b u _w => Noticed g f u ⦄ := by
  have same : Noticed g f f := ⟨h,rfl,rfl,rfl⟩
  unfold «structure».agreement.Cover.edge
  step with expr_runs at_ as ⟨e,_,sound⟩
  cases eq : e.term <;> simp only [eq,Sound] at sound
  case Dot r key v o z =>
    dsimp only
    step with reach_runs q h few cover inside sound.1 .Ordinary tight owed room as ⟨t,w,got⟩
    step with expand_runs q h few cover .Ordinary tight room got as ⟨t',w',last⟩
    refine via (fun u : graph.Instance × Changes × Option graph.Instance × Bool => u.1 = i) ?_ ?_
    · split
      · refine via (fun u : graph.Instance × Changes × Option graph.Instance × Bool => u.1 = i) ?_ ?_
        · cases t'.inferred_only with
          | none => ends rfl
          | some e =>
            dsimp only
            refine via (fun _ : Bool => True) ?_ (fun _ _ => returns rfl rfl)
            split <;> ends trivial
        · rintro ⟨u,_,_,_⟩ eq
          exact returns rfl eq
      · ends rfl
    rintro ⟨i',w'',o',prior⟩ eq
    dsimp only at eq
    simp only [uncurry_apply_pair,eq]
    refine via (fun u : «structure».Facts × Bool => Noticed g f u.1) ?_ ?_
    · split
      · ends same
      · step with summary_runs h inside as ⟨y⟩
        split
        · ends same
        · step with reference_runs h sound.1 as ⟨y⟩
          split
          · ends same
          · step with notice_runs h sound.1 as ⟨y,back,good,put⟩
            exact put _ {good with}
    rintro ⟨u,flag⟩ mid
    simp only [uncurry_apply_pair]
    dsimp only at mid ⊢
    step with reference_runs mid.1 at_ as ⟨y⟩
    split
    · ends mid
    refine via _ (fallback_runs q mid.1 _ key) (fun flag _ => ?_)
    split
    · step with notice_runs mid.1 at_ as ⟨y,back,good,put⟩
      obtain ⟨one,two,three,four⟩ := put {y with participates := true} {good with}
      exact ⟨one,two.trans mid.2.1,three.trans mid.2.2.1,four.trans mid.2.2.2⟩
    · ends mid
  all_goals ends same

end RustM4.Configured.SourceReachedSettlement.Agreed
