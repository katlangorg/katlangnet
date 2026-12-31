import Proofs.M4.SourceReachedSettlementClose

/-! One agreement round over a layer. It closes a cover, and then every
occurrence learns from it. The round returns on a stopped meter as well. Each
excluded name was paid for by a granted read, so the table of these names
never outgrows the work. -/

namespace RustM4.Configured.SourceReachedSettlement.Agreed

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».solve (Changes Queue)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {b d a n k : Nat}
  {x : «structure».agreement.Cover} {i : graph.Instance} {c : Changes} {m t : budget.Meter}

/-- The facts of a layer after some lookups. At most `b` names were excluded
before the log `c` was opened. -/
structure Ruled (g : graph.Graph) (a b : Nat) (f u : «structure».Facts) (c : Changes) : Prop where
  held : Held g u
  offers : u.offers = f.offers
  summaries : u.summaries = f.summaries
  owed : Owed g a 0 c 0
  absent : u.absent.entries.val.length ≤ b + c.reads.val

private theorem exclude_runs {u : «structure».Facts} (q : Ground g s d)
    (cover : Covers g.bodies.val.length x)
    (inside : i.val < g.bodies.val.length) {key : graph.Name}
    (low : key.val < g.names.words.val.length) (tight : a < Usize.max) (room : b + a ≤ Usize.max)
    (h : Ruled g a b f u c) :
    «structure».agreement.Cover.exclude_open x g s u i key c ⦃ _e v w => Ruled g a b f v w ⦄ := by
  unfold «structure».agreement.Cover.exclude_open
  refine via _ (summary_runs h.held inside) (fun y _ => ?_)
  split
  · ends h
  refine via (fun _ : Bool => True) ?_ (fun current _ => ?_)
  · unfold scope.Scopes.current
    simp only [fetch,deref_val]
    cases s.levels.val[i.val]? with
    | none => ends trivial
    | some l =>
      branches
      split <;> ends trivial
  split
  case isFalse => ends h
  refine via _ (index_runs h.held.absent i key) (fun o _ => ?_)
  dsimp only
  split
  · ends h
  step with offered_runs q h.held cover inside low h.owed tight as ⟨o,w,offer⟩
  obtain ⟨kept,grow,paid⟩ := offer
  have old := h.absent
  cases o with
  | none => ends ⟨h.held,h.offers,h.summaries,kept,by omega⟩
  | some v =>
    obtain ⟨_,_,more,top⟩ := paid v rfl
    dsimp only
    refine via (fun _ : Bool => True) ?_ (fun empty _ => ?_)
    · ends trivial
    split
    case isFalse => ends ⟨h.held,h.offers,h.summaries,kept,by omega⟩
    obtain ⟨fresh,z,run,keys,_,rest⟩ := Ownership.insert h.held.absent i key () (by omega)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    refine returns rfl ⟨{h.held with absent := keys},h.offers,h.summaries,kept,?_⟩
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at rest
      subst rest
      dsimp only
      omega
    | true =>
      simp only [↓reduceIte] at rest
      simp only [rest.1,List.length_append,List.length_singleton]
      omega

private theorem rule_loop (q : Ground g s d) (cover : Covers g.bodies.val.length x) {key : graph.Name}
    (low : key.val < g.names.words.val.length) (tight : a < Usize.max) (room : b + a ≤ Usize.max)
    {j : Nat} {o : Option graph.Instance} (up : Climb s j o) :
    ∀ (u : «structure».Facts) (c : Changes) (e : Bool), Ruled g a b f u c →
    «structure».agreement.Cover.rule_out_loop o x g s u key c e ⦃ _e v w => Ruled g a b f v w ⦄ := by
  induction up with
  | top =>
    intro u c e h
    rw [«structure».agreement.Cover.rule_out_loop.eq_def]
    exact returns rfl h
  | @up j e l read _ ih =>
    intro u c e' h
    have inside : e.val < g.bodies.val.length :=
      q.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    have parent := (SourceScheduledTables.level_iff (s := s) (i := e) l).mpr read
    rw [«structure».agreement.Cover.rule_out_loop.eq_def]
    dsimp only
    step with exclude_runs q cover inside low tight room h as ⟨yes,v,w,next⟩
    refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
    · split <;> ends trivial
    rw [parent,bind_ok]
    exact ih v w flag next

/-- Every excluded name of a clean run was paid for. -/
def Lacking (m : budget.Meter) (f : «structure».Facts) : Prop :=
  m.failure = none → f.absent.entries.val.length ≤ m.work.val

theorem Lacking.room (h : Lacking m f) : f.absent.entries.val.length + left m ≤ Usize.max := by
  have size : f.absent.entries.val.length ≤ Usize.max := f.absent.entries.property
  have here : m.work.val ≤ Usize.max := by scalar_tac
  have high : m.max_work.val ≤ Usize.max := by scalar_tac
  unfold left
  cases failed : m.failure with
  | some e => exact size
  | none =>
    have := h failed
    dsimp only
    omega

/-- One layer after an observation. -/
structure Seen (g : graph.Graph) (m : budget.Meter) (f : «structure».Facts)
    (u : «structure».Facts) (t : budget.Meter) : Prop where
  held : Held g u
  offers : u.offers = f.offers
  summaries : u.summaries = f.summaries
  worked : Worked m t
  lacking : Lacking t u

private theorem apply_loop (q : Ground g s d) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length) (form : Bool)
    {l : scope.Level} (at_ : s.levels.val[i.val]? = some l) : ∀ (r : Nat) (u : «structure».Facts)
    (t : budget.Meter) (e : Bool) (j : Usize), l.occurrences.val.length ≤ j.val + r →
    left t + (d+1) ≤ Usize.max → left t < Usize.max → Seen g m f u t →
    «structure».agreement.Cover.apply_loop x g s u i t form e j ⦃ _e v w => Seen g m f v w ⦄ := by
  have parent := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr at_
  have written := q.occurrences l (List.mem_of_getElem? at_)
  intro r
  induction r with
  | zero =>
    intro u t e j done _ _ h
    rw [«structure».agreement.Cover.apply_loop.eq_def,parent,bind_ok]
    simp only [fetch,deref_val,bind_ok]
    rw [List.getElem?_eq_none (by omega)]
    exact returns rfl h
  | succ r ih =>
    intro u t e j size room tight h
    rw [«structure».agreement.Cover.apply_loop.eq_def,parent,bind_ok]
    simp only [fetch,deref_val,bind_ok]
    cases get : l.occurrences.val[j.val]? with
    | none => exact returns rfl h
    | some v =>
      have node := written v (List.mem_of_getElem? get)
      dsimp only
      step with SourceScheduledSettlement.add_runs as ⟨j',next⟩
      have next : j'.val = min Usize.max (j.val + 1) := by rw [next]; exact one_more j
      have wide := (List.getElem?_eq_some_iff.mp get).choose
      have small : l.occurrences.val.length ≤ Usize.max := l.occurrences.property
      step with left_runs as ⟨free,eq⟩
      refine via _ (Owed.start (g := g) free) (fun c fresh => ?_)
      obtain ⟨fresh,zero_⟩ := fresh
      rw [eq] at fresh
      have fill := h.lacking.room
      have first : Ruled g (left t) u.absent.entries.val.length f u c :=
        ⟨h.held,h.offers,h.summaries,fresh,Nat.le_add_right ..⟩
      step with reference_runs h.held node as ⟨fact,_,_⟩
      step with expr_runs node as ⟨ex,_,sound⟩
      refine via (fun p : «structure».Facts × Bool × Changes × «structure».Reference =>
        Ruled g (left t) u.absent.entries.val.length f p.1 p.2.2.1 ∧
          ((∀ key, ex.term ≠ .Read key) → p.1 = u)) ?_ ?_
      · cases term : ex.term <;> simp only [term,Sound] at sound
        case Read key =>
          dsimp only
          refine via (fun _ : «structure».Resolution × Bool => True) ?_ ?_
          · cases fact.resolution <;> ends trivial
          rintro ⟨res,flag⟩ _
          simp only [uncurry_apply_pair]
          refine via (fun p : «structure».Facts × Bool × Changes =>
            Ruled g (left t) u.absent.entries.val.length f p.1 p.2.2) ?_ ?_
          · split
            · unfold «structure».agreement.Cover.rule_out
              step with rule_loop q cover sound tight fill (q.climb i inside) u c false first
                as ⟨yes,v',w,good⟩
              refine via (fun _ : Bool => True) ?_ (fun _ _ => returns rfl good)
              split <;> ends trivial
            · ends first
          · rintro ⟨v',e',w⟩ good
            exact returns rfl ⟨good,fun no => absurd rfl (no key)⟩
        all_goals ends ⟨first,fun _ => rfl⟩
      rintro ⟨u1,e1,c1,fact1⟩ ⟨mid,same⟩
      simp only [uncurry_apply_pair]
      dsimp only at mid same ⊢
      refine via (fun p : «structure».Facts × Bool × Changes => Held g p.1 ∧
        p.1.offers = f.offers ∧ p.1.summaries = f.summaries ∧
          p.1.absent.entries.val.length ≤ u.absent.entries.val.length + p.2.2.reads.val) ?_ ?_
      · have stay : Held g u1 ∧ u1.offers = f.offers ∧ u1.summaries = f.summaries ∧
          u1.absent.entries.val.length ≤ u.absent.entries.val.length + c1.reads.val :=
          ⟨mid.held,mid.offers,mid.summaries,mid.absent⟩
        split
        case isFalse => ends stay
        refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
        · cases fact1.route <;> ends trivial
        split
        case isFalse => ends stay
        cases term : ex.term
        case Dot =>
          simp only [bind_ok,↓reduceIte]
          have eq : u1 = u := same (by simp [term])
          step with edge_runs q mid.held few cover inside node tight mid.owed (by omega)
            as ⟨yes,v',w,good⟩
          refine via (fun _ : Bool => True) ?_ (fun _ _ => returns rfl ⟨good.1,
            good.2.1.trans mid.offers,good.2.2.2.trans mid.summaries,?_⟩)
          · split <;> ends trivial
          · dsimp only
            rw [good.2.2.1,eq]
            omega
        all_goals ends stay
      rintro ⟨u2,e2,c2⟩ ⟨held,offers,kept,count⟩
      simp only [uncurry_apply_pair]
      dsimp only at held offers kept count ⊢
      step with certify_runs as ⟨yes,t',worked,paid,dead⟩
      have total := h.worked.trans worked
      have less := worked.less
      split
      · next yes =>
        obtain ⟨clean,spent,_⟩ := paid yes
        exact ih u2 t' e2 j' (by omega) (by omega) (by omega) ⟨held,offers,kept,total,fun _ => by
          have := h.lacking (worked.clean clean)
          omega⟩
      · next no =>
        refine returns rfl ⟨held,offers,kept,total,fun clean => ?_⟩
        exact absurd clean (dead (Bool.eq_false_iff.mpr no))

theorem apply_runs (q : Ground g s d) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length) (form : Bool)
    {u : «structure».Facts} (room : left t + (d+1) ≤ Usize.max) (tight : left t < Usize.max)
    (h : Seen g m f u t) :
    «structure».agreement.Cover.apply x g s u i t form ⦃ _e v w => Seen g m f v w ⦄ := by
  have at_ := List.getElem?_eq_getElem (q.levels ▸ inside : i.val < s.levels.val.length)
  exact apply_loop q few cover inside form at_ _ u t false 0#usize (Nat.le_add_left ..) room tight h

theorem undecided_runs (h : Held g f) {m : graph.Node} (at_ : Written g m) :
    «structure».inputs.Facts.undecided f g m ⦃ _b => True ⦄ := by
  unfold «structure».inputs.Facts.undecided
  step with expr_runs at_ as ⟨e⟩
  cases e.term
  case Dot _ key _ _ _ =>
    dsimp only
    step with reference_runs h at_ as ⟨r⟩
    refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
    · cases r.route <;> ends trivial
    split
    · split
      · ends trivial
      · refine via (fun _ : Option «structure».Intrinsic => True) ?_ (fun _ _ => returns rfl trivial)
        unfold «structure».Facts.intrinsic
        dsimp only
        repeat' first | split | exact returns rfl trivial
    · ends trivial
  all_goals ends trivial

private theorem waits_loop (h : Held g f) : ∀ (xs : List graph.Node) (it : Iter graph.Node)
    (e : Bool), Rest it xs → (∀ m ∈ xs, Written g m) →
    «structure».agreement.waits_loop it g f e ⦃ _b => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it e pending _
    rw [«structure».agreement.waits_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl trivial
  | cons m xs ih =>
    intro it e pending written
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ m ∈ xs, Written g m := fun m hit => written m (by simp [hit])
    rw [«structure».agreement.waits_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (undecided_runs h (written m (by simp))) (fun flag _ => ?_)
    split <;> exact ih next _ later rest

theorem waits_runs (q : Ground g s d) (h : Held g f) (inside : i.val < g.bodies.val.length)
    (form : Bool) : «structure».agreement.waits g s f i form ⦃ _b => True ⦄ := by
  unfold «structure».agreement.waits
  step with summary_runs h inside as ⟨y⟩
  refine via (fun _ : Bool => True) ?_ (fun found _ => ?_)
  · split
    · split <;> ends trivial
    · ends trivial
  split
  · split
    · ends trivial
    · step with level_runs q inside as ⟨l,_,written⟩
      step with iter_runs as ⟨it,rest⟩
      exact waits_loop h _ it _ rest written
  · ends trivial

private theorem pending_loop (q : Ground g s d) (h : Held g f) (form : Bool) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (e : Bool), Rest it xs →
    (∀ i ∈ xs, i.val < g.bodies.val.length) →
    «structure».agreement.observe_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused
      s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f form e
      ⦃ _b => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it e pending _
    rw [«structure».agreement.observe_loop0.eq_def,exhausted pending,bind_ok]
    exact returns rfl trivial
  | cons i xs ih =>
    intro it e pending low
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ i ∈ xs, i.val < g.bodies.val.length := fun i hit => low i (by simp [hit])
    rw [«structure».agreement.observe_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (waits_runs q h (low i (by simp)) form) (fun flag _ => ?_)
    split <;> exact ih next _ later rest

private theorem learn_loop (q : Ground g s d) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (form : Bool) (room : left m + (d+1) ≤ Usize.max) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (u : «structure».Facts)
    (t : budget.Meter) (e : Bool), Rest it xs → (∀ i ∈ xs, i.val < g.bodies.val.length) →
    Seen g m f u t →
    «structure».agreement.observe_loop1 it g s.levels s.order s.earlier s.start s.regions s.unused
      s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads u t form x e
      ⦃ _b v w => Seen g m f v w ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it u t e pending _ h
    rw [«structure».agreement.observe_loop1.eq_def,exhausted pending,bind_ok]
    exact returns rfl h
  | cons i xs ih =>
    intro it u t e pending low h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ i ∈ xs, i.val < g.bodies.val.length := fun i hit => low i (by simp [hit])
    have less := h.worked.less
    rw [«structure».agreement.observe_loop1.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨flag,v,w⟩,run,good⟩ := finishes (apply_runs q few cover (low i (by simp)) form
      (u := u) (t := t) (by omega) (by omega) h)
    refine via (fun p : Bool × «structure».Facts × budget.Meter => Seen g m f p.2.1 p.2.2)
      (returns run good) ?_
    rintro ⟨flag,v,w⟩ good
    simp only [uncurry_apply_pair]
    split <;> exact ih next v w _ later rest good

private theorem cover_loop (h : Held g f) (few : g.bodies.val.length < Usize.max) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance)
    (v : alloc.vec.Vec «structure».agreement.Alternatives), Rest it xs →
    (∀ i ∈ xs, i.val < g.bodies.val.length) → v.val.length + xs.length ≤ Usize.max →
    (∀ y ∈ v.val, Three g.bodies.val.length y) →
    «structure».agreement.Cover.new_loop it f v ⦃ z =>
      ∀ y ∈ z.val, Three g.bodies.val.length y ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v pending _ _ ok
    rw [«structure».agreement.Cover.new_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ok
  | cons i xs ih =>
    intro it v pending low room ok
    simp only [List.length_cons] at room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ i ∈ xs, i.val < g.bodies.val.length := fun i hit => low i (by simp [hit])
    rw [«structure».agreement.Cover.new_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    step with summary_runs h (low i (by simp)) as ⟨y,_,sums⟩
    step with base_runs few sums.direct as ⟨one,ok1⟩
    step with base_runs few sums.surface as ⟨two,ok2⟩
    step with empty_runs g.bodies.val.length as ⟨three,ok3,_⟩
    obtain ⟨u,push,eq⟩ := RustM2.push v (⟨one,two,three⟩ : «structure».agreement.Alternatives)
      (by omega)
    rw [push,bind_ok]
    refine ih next u later rest
      (by simp only [eq,List.length_append,List.length_singleton]; omega) ?_
    simp only [eq,List.mem_append,List.mem_singleton]
    rintro y (hit|rfl)
    · exact ok y hit
    · exact ⟨ok1,ok2,ok3⟩

/-- One agreement round returns on every meter with the stated room. -/
theorem observe_runs (q : Ground g s d) (seats : Seated g s) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (slack : Slack g s d m) (lacks : Lacking m f)
    (form : Bool) : «structure».agreement.observe g s f m form ⦃ _b u t => Seen g m f u t ⦄ := by
  have same : Seen g m f f m := ⟨h,rfl,rfl,.refl m,lacks⟩
  unfold «structure».agreement.observe
  refine via _ (iter_runs s.order) (fun it rest => ?_)
  refine via _ (pending_loop q h form _ it false rest q.listed) (fun flag _ => ?_)
  split
  case isFalse => ends same
  dsimp only
  split
  · ends same
  refine via (fun x => Covers g.bodies.val.length x) ?_ (fun x cover => ?_)
  · unfold «structure».agreement.Cover.new
    step with iter_runs as ⟨it,rest⟩
    refine via _ (cover_loop h few _ it (alloc.vec.Vec.new _) rest q.listed (by simp) (by simp))
      (fun v ok => returns rfl ok)
  refine via (fun p : «structure».agreement.Cover × budget.Meter =>
    Covers g.bodies.val.length p.1 ∧ Worked m p.2) (close_runs q seats h few cover slack) ?_
  rintro ⟨y,t⟩ ⟨good,worked⟩
  simp only [uncurry_apply_pair]
  dsimp only at good worked ⊢
  have next : Seen g m f f t := ⟨h,rfl,rfl,worked,fun clean => by
    have := lacks (worked.clean clean)
    have := worked.work
    omega⟩
  split
  · refine via _ (iter_runs s.order) (fun it rest => ?_)
    cases empty : s.order.val with
    | nil =>
      rw [empty] at rest
      rw [«structure».agreement.observe_loop1.eq_def,exhausted rest,bind_ok]
      exact returns rfl next
    | cons i xs =>
      have some_ := slack.heads i (by simp [empty])
      exact learn_loop q few good form (by omega) _ it f t false rest q.listed next
  · ends next

end RustM4.Configured.SourceReachedSettlement.Agreed
