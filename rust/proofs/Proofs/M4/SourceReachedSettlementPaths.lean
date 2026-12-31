import Proofs.M4.SourceReachedSettlementCovers

/-! One refinement of the cover. A body reads its open targets and its own
row twice. Each of these paths adds only bodies whose reads were granted,
except for its head. -/

namespace RustM4.Configured.SourceReachedSettlement.Agreed

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».solve (Changes)
open katlang_kernel.«structure».agreement (Path)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {b d a n k : Nat}
  {x : «structure».agreement.Cover} {i : graph.Instance} {c : Changes}

/-- The bodies that the head of a path may bring for free. -/
def Heads (d : Nat) : Path → Nat
  | .Ordinary => d+1
  | _ => 1

theorem Heads.one (d : Nat) (p : Path) : 1 ≤ Heads d p := by
  cases p <;> simp [Heads]

/-- A set together with the log that paid for it. -/
def Bought (g : graph.Graph) (a n k : Nat) (z : «structure».agreement.Set) (w : Changes) : Prop :=
  Fits g.bodies.val.length z ∧ Owed g a n w (z.ids.val.length + k)

theorem head_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length)
    {m : graph.Node} (at_ : Written g m) (p : Path) (tight : a < Usize.max)
    (owed : Owed g a n c k) (room : a + (n + Heads d p) ≤ Usize.max) :
    «structure».agreement.Cover.head x g s f (i,m) p c ⦃ z w => Bought g a (n + Heads d p) k z w ⦄ := by
  have one := Heads.one d p
  have single : ∀ {z : «structure».agreement.Set}, z.ids.val.length ≤ 1 →
      Owed g a (n + Heads d p) c (z.ids.val.length + k) := fun le =>
    ((owed.free 1).fewer (by omega)).wider (by omega)
  unfold «structure».agreement.Cover.head
  simp only [uncurry_apply_pair]
  step with empty_runs g.bodies.val.length as ⟨y,fits,none_⟩
  have blank : Bought g a (n + Heads d p) k y c := ⟨fits,single (by simp [none_])⟩
  have marked : ∀ (r e : Bool), Bought g a (n + Heads d p) k {y with runtime := r, failure := e} c :=
    fun _ _ => ⟨fits.same rfl rfl,single (by simp [none_])⟩
  step with expr_runs at_ as ⟨e,read,sound⟩
  cases eq : e.term <;> simp only [eq,Sound] at sound
  case Read key =>
    refine via (fun ordinary : Bool => ordinary = true → Heads d p = d+1) ?_ (fun ordinary use => ?_)
    · cases p <;> ends (by simp [Heads])
    split
    · next yes =>
      have heads := use yes
      step with reference_runs h at_ as ⟨r,stored,refers⟩
      cases res : r.resolution
      case Unused => ends blank
      case Pending =>
        dsimp only
        rw [heads] at room ⊢
        exact uncertain_runs q h few cover inside sound tight owed room
      case Present =>
        dsimp only
        rw [heads] at room ⊢
        exact uncertain_runs q h few cover inside sound tight owed room
      case Missing => ends marked true y.failure
      case Parameter => ends marked true y.failure
      case Direct m =>
        have low : m.val < g.members.val.length := by
          have := refers.resolution
          rwa [res] at this
        step with property_runs q low as ⟨v,body⟩
        step with join_runs fits few body as ⟨z,good,size⟩
        exact ⟨good,single (by simpa [none_] using size)⟩
      case Opened _ m =>
        have low : m.val < g.members.val.length := by
          have := refers.resolution
          rwa [res] at this
        step with property_runs q low as ⟨v,body⟩
        step with join_runs fits few body as ⟨z,good,size⟩
        exact ⟨good,single (by simpa [none_] using size)⟩
      case Ambiguous => ends marked y.runtime true
    · step with named_runs q few inside key p as ⟨z,good,size⟩
      exact ⟨good,single size⟩
  case Parameter => ends marked true y.failure
  case Block e =>
    step with join_runs fits few sound as ⟨z,good,size⟩
    exact ⟨good,single (by simpa [none_] using size)⟩
  all_goals ends blank

theorem base_runs (few : g.bodies.val.length < Usize.max) {v : «structure».Namespace}
    (ok : Spaced g v) : «structure».agreement.base v ⦃ z => Fits g.bodies.val.length z ⦄ := by
  unfold «structure».agreement.base
  step with empty_runs g.bodies.val.length as ⟨y,fits,_⟩
  cases v
  case Known e =>
    step with join_runs fits few ok as ⟨z,good,_⟩
    exact good
  case Runtime => ends fits.same rfl rfl
  case Failure => ends fits.same rfl rfl
  all_goals ends fits

private theorem expand_loop (q : Ground g s d) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (cover : Covers g.bodies.val.length x) (p : Path)
    (tight : a < Usize.max) (room : a + n ≤ Usize.max) : ∀ (xs : List graph.Instance)
    (it : Iter graph.Instance) (c : Changes) (r : «structure».agreement.Set), Rest it xs →
    (∀ i ∈ xs, i.val < g.bodies.val.length) → Fits g.bodies.val.length r →
    Owed g a n c (xs.length + (r.ids.val.length + k)) →
    «structure».agreement.Cover.expand_loop it x s f p c r ⦃ z w => Bought g a n k z w ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c r pending _ fits owed
    rw [«structure».agreement.Cover.expand_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨fits,owed.fewer (by simp)⟩
  | cons i xs ih =>
    intro it c r pending low fits owed
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have inside := low i (by simp)
    have low : ∀ i ∈ xs, i.val < g.bodies.val.length := fun i hit => low i (by simp [hit])
    rw [«structure».agreement.Cover.expand_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    step with hold_runs (k := xs.length + (r.ids.val.length + k))
      (owed.fewer (by simp only [List.length_cons]; omega)) room inside as ⟨u,wait,_⟩
    have tail : ∀ y : «structure».agreement.Set, Fits g.bodies.val.length y →
        (do
          let i1 ← lift (core.num.Usize.saturating_add (alloc.vec.Vec.len y.ids) 1#usize)
          let (b, log2) ← «structure».solve.Changes.reserve u i1
          if b
          then
            let (_, result1) ← «structure».agreement.Set.include r y
            «structure».agreement.Cover.expand_loop next x s f p log2 result1
          else «structure».agreement.Cover.expand_loop next x s f p log2 r) ⦃ z w =>
            Bought g a n k z w ⦄ := by
      intro y good
      step with SourceScheduledSettlement.add_runs as ⟨m,eq⟩
      have count := one_more (alloc.vec.Vec.len y.ids)
      rw [← eq] at count
      have len : (alloc.vec.Vec.len y.ids).val = y.ids.val.length := alloc.vec.Vec.len_val y.ids
      step with reserve_runs wait tight m as ⟨yes,z,kept,_,paid⟩
      split
      · next yes =>
        obtain ⟨paid,sum,top⟩ := paid yes
        step with include_runs fits good few as ⟨_,w,fine,size⟩
        exact ih next z w later low fine (paid.fewer (by omega))
      · exact ih next z r later low fits kept
    step with seat_runs q cover inside as ⟨o,ok⟩
    cases o with
    | none =>
      dsimp only
      step with summary_runs h inside as ⟨y,_,sums⟩
      refine via (fun v => Spaced g v) ?_ (fun v spaced => ?_)
      · cases p <;> first | ends sums.direct | ends sums.surface
      · refine via _ (base_runs few spaced) (fun y good => ?_)
        exact tail y good
    | some v =>
      dsimp only
      obtain ⟨one,two,_⟩ := ok v rfl
      refine via (fun y => Fits g.bodies.val.length y) ?_ (fun y good => tail y good)
      cases p <;> first | ends one | ends two

theorem expand_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (p : Path) (tight : a < Usize.max)
    (room : a + n ≤ Usize.max) {r : «structure».agreement.Set} (got : Bought g a n k r c) :
    «structure».agreement.Cover.expand x s f r p c ⦃ z w => Bought g a n k z w ⦄ := by
  unfold «structure».agreement.Cover.expand
  step with empty_runs g.bodies.val.length as ⟨y,fits,none_⟩
  refine via (fun _ : Bool => True) ?_ (fun ordinary _ => ?_)
  · cases p <;> ends trivial
  refine via (fun u : «structure».agreement.Set × «structure».agreement.Set =>
    u.1 = r ∧ Fits g.bodies.val.length u.2 ∧ u.2.ids.val = []) ?_ ?_
  · cases ordinary
    · ends ⟨rfl,fits,none_⟩
    · ends ⟨rfl,fits.same rfl rfl,none_⟩
  rintro ⟨_,z⟩ ⟨rfl,good,none_⟩
  simp only [uncurry_apply_pair]
  dsimp only at good none_ ⊢
  step with iter_runs as ⟨it,rest⟩
  exact expand_loop q h few cover p tight room _ it c z rest got.1.low good
    (got.2.fewer (by simp [none_]))

private theorem children_loop (q : Ground g s d) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (p : Path) (key : graph.Name) (ordinary : Bool) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (r : «structure».agreement.Set),
    Rest it xs → Fits g.bodies.val.length r →
    «structure».agreement.children_loop it g s f p key r ordinary ⦃ z =>
      Fits g.bodies.val.length z ∧ z.ids.val.length ≤ r.ids.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r pending fits
    rw [«structure».agreement.children_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨fits,le_rfl⟩
  | cons i xs ih =>
    intro it r pending fits
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have skip : ∀ z : «structure».agreement.Set, z.ids = r.ids → z.seen = r.seen →
        «structure».agreement.children_loop next g s f p key z ordinary ⦃ z =>
          Fits g.bodies.val.length z ∧
            z.ids.val.length ≤ r.ids.val.length + (i :: xs).length ⦄ := by
      intro z ids seen
      obtain ⟨u,run,good,size⟩ := finishes (ih next z later (fits.same ids seen))
      rw [ids] at size
      exact returns run ⟨good,by simp only [List.length_cons]; omega⟩
    rw [«structure».agreement.children_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
    · cases p <;> ends trivial
    refine via (fun o : Option graph.Member => ∀ m, o = some m → m.val < g.members.val.length) ?_
      (fun o stored => ?_)
    · split
      · exact exported_runs q h i key
      · exact member_runs q i key
    cases o with
    | none =>
      dsimp only
      split
      · refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
        · unfold «structure».Facts.branch_member
          exact via _ (index_runs h.branches i key) (fun _ _ => returns rfl trivial)
        · split
          · exact skip _ rfl rfl
          · exact skip r rfl rfl
      · exact skip r rfl rfl
    | some m =>
      dsimp only
      step with property_runs q (stored m rfl) as ⟨v,body⟩
      step with join_runs fits few body as ⟨z,good,size⟩
      obtain ⟨u,run,fine,more⟩ := finishes (ih next z later good)
      exact returns run ⟨fine,by simp only [List.length_cons]; omega⟩

theorem children_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (r : «structure».agreement.Set) (p : Path) (key : graph.Name) :
    «structure».agreement.children g s f r p key ⦃ z => Fits g.bodies.val.length z ∧
      z.ids.val.length ≤ r.ids.val.length ⦄ := by
  unfold «structure».agreement.children
  step with empty_runs g.bodies.val.length as ⟨y,fits,none_⟩
  refine via (fun _ : Bool => True) ?_ (fun ordinary _ => ?_)
  · cases p <;> ends trivial
  refine via (fun u : «structure».agreement.Set × «structure».agreement.Set =>
    u.1 = r ∧ u.2.ids = y.ids ∧ u.2.seen = y.seen) ?_ ?_
  · cases ordinary
    · ends ⟨rfl,rfl,rfl⟩
    · simp only [↓reduceIte]
      refine via (fun u : «structure».agreement.Set => u.ids = y.ids ∧ u.seen = y.seen) ?_
        (fun u same => returns rfl ⟨rfl,same⟩)
      split
      · step with runtime_runs as ⟨_,z,ids,seen⟩
        exact ⟨ids,seen⟩
      · ends ⟨rfl,rfl⟩
  rintro ⟨u,z⟩ ⟨eq,ids,seen⟩
  simp only [uncurry_apply_pair]
  dsimp only at eq ids seen
  rw [eq]
  refine via (fun u : «structure».agreement.Set × Bool => u.1 = r) ?_ ?_
  · cases ordinary <;> ends rfl
  rintro ⟨u,flag⟩ eq
  simp only [uncurry_apply_pair]
  dsimp only at eq ⊢
  rw [eq]
  step with iter_runs as ⟨it,rest⟩
  obtain ⟨u,run,good,size⟩ := finishes (children_loop q h few p key ordinary _ it
    {z with failure := flag} rest (fits.same ids seen))
  refine returns run ⟨good,?_⟩
  simpa [ids,none_] using size

private theorem edges_loop : ∀ h (m : graph.Node) (y : walk.Pending graph.Name) (j : Nat),
    h + j ≤ 1024 → Tall g h m → SourceScheduledSettlement.Stack (fun v => v.val < g.names.words.val.length) j y →
    «structure».agreement.Cover.reach_loop0 g m y ⦃ e z => Written g e ∧
      SourceScheduledSettlement.Stack (fun v => v.val < g.names.words.val.length) 1024 z ⦄ := by
  intro h
  induction h with
  | zero => intro m _ _ _ t; cases t
  | succ h ih =>
    intro m y j le t stack
    have whole : Written g m := t.weaken (by omega)
    obtain ⟨e,read,sound⟩ := whole.sound
    rw [«structure».agreement.Cover.reach_loop0.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    have stay : Written g m ∧ SourceScheduledSettlement.Stack (fun v => v.val < g.names.words.val.length) 1024 y :=
      ⟨whole,stack.weaken (by omega)⟩
    cases eq : e.term
    case Dot r key v o z =>
      have down := receiver_tall t read eq
      rw [eq] at sound
      cases o with
      | some _ => ends stay
      | none =>
        dsimp only
        have := SourceScheduledSettlement.small_max
        step with push_runs stack (by omega) sound.2 as ⟨u,more⟩
        step with plain_tall (by omega) down as ⟨m',ok⟩
        exact ih m' u (j+1) (by omega) ok more
    all_goals ends stay

private theorem steps_loop (q : Ground g s d) (h : Held g f)
    (few : g.bodies.val.length < Usize.max) (cover : Covers g.bodies.val.length x) (p : Path)
    (tight : a < Usize.max) (room : a + n ≤ Usize.max) {P : graph.Name → Prop} {j : Nat} :
    ∀ (r : Nat) (y : walk.Pending graph.Name) (c : Changes) (z : «structure».agreement.Set),
    y.cursor.val ≤ r → SourceScheduledSettlement.Stack P j y → Bought g a n k z c →
    «structure».agreement.Cover.reach_loop1 y x g s f p c z ⦃ z w => Bought g a n k z w ⦄ := by
  intro r
  induction r with
  | zero =>
    intro y c z low stack got
    rw [«structure».agreement.Cover.reach_loop1.eq_def]
    step with pop_runs stack as ⟨o,u,_,last⟩
    cases o with
    | none => ends got
    | some key => exact absurd (last key rfl).2 (by omega)
  | succ r ih =>
    intro y c z low stack got
    rw [«structure».agreement.Cover.reach_loop1.eq_def]
    step with pop_runs stack as ⟨o,u,rest,last⟩
    cases o with
    | none => ends got
    | some key =>
      dsimp only
      step with expand_runs q h few cover p tight room got as ⟨e,w,more⟩
      step with children_runs q h few e p key as ⟨z',good,size⟩
      exact ih u w z' (by have := (last key rfl).2; omega) rest ⟨good,more.2.fewer (by omega)⟩

/-- A whole path returns the bodies that it may name. -/
theorem reach_runs (q : Ground g s d) (h : Held g f) (few : g.bodies.val.length < Usize.max)
    (cover : Covers g.bodies.val.length x) (inside : i.val < g.bodies.val.length)
    {m : graph.Node} (at_ : Written g m) (p : Path) (tight : a < Usize.max)
    (owed : Owed g a n c k) (room : a + (n + Heads d p) ≤ Usize.max) :
    «structure».agreement.Cover.reach x g s f (i,m) p c ⦃ z w =>
      Bought g a (n + Heads d p) k z w ⦄ := by
  unfold «structure».agreement.Cover.reach
  simp only [uncurry_apply_pair]
  step with plain_tall le_rfl at_ as ⟨m',tall⟩
  step with stack_new (fun v : graph.Name => v.val < g.names.words.val.length) as ⟨y,stack⟩
  step with edges_loop 1024 m' y 0 le_rfl tall stack as ⟨e,z,top,rest⟩
  step with head_runs q h few cover inside top p tight owed room as ⟨r,w,got⟩
  exact steps_loop q h few cover p tight room z.cursor.val z w r le_rfl rest got

end RustM4.Configured.SourceReachedSettlement.Agreed
