import Proofs.M4.SourceAnsweringReach

/-! One refinement of a body in a cover. The new sets hold whatever the row and
the targets of the body find under the present namespaces. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».agreement
open katlang_kernel.«structure».solve (Changes)

variable {α β : Type} {g : graph.Graph} {s : scope.Scopes} {f : Facts} {cover : Cover}
  {path : agreement.Path} {i : graph.Instance} {n : graph.Node} {c d e : Changes}
  {r q : agreement.Set} {w : graph.Name}

/-- A function that continues the log which it was given. -/
private def Ahead (c : Changes) (m : Result (α × Changes)) : Prop :=
  Returns (fun p => Onward c p.2) m

private theorem Ahead.ok {x : α} (h : Onward c d) : Ahead c (.ok (x,d)) := by
  intro y run
  cases Result.ok_injective run
  exact h

private theorem Ahead.bind {m : Result (β × Changes)} {k : β × Changes → Result (α × Changes)}
    (h : Ahead c m) (rest : ∀ x d, Onward c d → Ahead c (k (x,d))) :
    Ahead c (Aeneas.Std.bind m k) := by
  intro y run
  obtain ⟨⟨x,d⟩,first,run⟩ := returned run
  exact rest x d (h _ first) y run

private theorem Ahead.wait {k : Changes → Result (α × Changes)} {i : graph.Instance}
    (h : Onward c d) (rest : ∀ e, Onward c e → Ahead c (k e)) :
    Ahead c (Aeneas.Std.bind (solve.Changes.wait d i) k) := by
  intro y run
  obtain ⟨e,first,run⟩ := returned run
  exact rest e (h.trans (waiting first).1) y run

private theorem Ahead.skip {m : Result β} {k : β → Result (α × Changes)}
    (rest : ∀ x, Ahead c (k x)) : Ahead c (Aeneas.Std.bind m k) := by
  intro y run
  obtain ⟨x,_,run⟩ := returned run
  exact rest x y run

private theorem reserves {k : Usize} (h : Onward c d) : Ahead c (solve.Changes.reserve d k) :=
  fun _ run => h.trans (reserving run).1

/-- A call that is known to continue the log. -/
local syntax "known" : tactic
local macro_rules | `(tactic| known) => `(tactic| assumption)
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine reserves ?_); assumption))

/-- Walks through a function that only continues its log. -/
local macro "continues" : tactic => `(tactic| repeat' first
  | known
  | (refine Ahead.ok ?_; assumption)
  | (refine Ahead.wait ?_ ?_; (assumption); intro _ _)
  | (refine Ahead.bind ?_ ?_; rotate_left; intro _ _ _; rotate_left)
  | (refine Ahead.skip ?_; first | (simp only [Prod.forall,uncurry_apply_pair]; intros) | intro _)
  | split
  | simp only [uncurry_apply_pair]
  | dsimp only)

private theorem offered_one (h : Onward c d) : Ahead c (opens.Facts.offered f g s i w d) := by
  unfold opens.Facts.offered
  continues
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine offered_one ?_); assumption))

private theorem offered_set (h : Onward c d) : Ahead c (agreement.Set.offered r g s f w d) := by
  unfold agreement.Set.offered
  continues
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine offered_set ?_); assumption))

private theorem offered_all (h : Onward c d) : Ahead c (Cover.offered cover g s f i w d) := by
  unfold Cover.offered
  continues
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine offered_all ?_); assumption))

private theorem doubts_loop : ∀ o f w d r, Onward c d →
    Ahead c (Cover.uncertain_loop o cover g s f i w d r) := by
  apply Cover.uncertain_loop.fixpoint_induct cover g s i
    (motive := fun loop => ∀ o f w d r, Onward c d → Ahead c (loop o f w d r))
  · frame_admissible
  intro loop ih o f w d r h
  dsimp only
  continues
  exact ih _ _ _ _ _ (by assumption)

private theorem doubts (h : Onward c d) : Ahead c (Cover.uncertain cover g s f i w d) := by
  have loop := fun o r => doubts_loop (cover := cover) (g := g) (s := s) (i := i) o f w d r h
  unfold Cover.uncertain
  continues
  exact loop _ _
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine doubts ?_); assumption))

private theorem heads_on {m : graph.Instance × graph.Node} (h : Onward c d) :
    Ahead c (Cover.head cover g s f m path d) := by
  unfold Cover.head
  continues
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine heads_on ?_); assumption))

private theorem widens_loop : ∀ it d r, Onward c d →
    Ahead c (Cover.expand_loop it cover s f path d r) := by
  apply Cover.expand_loop.fixpoint_induct cover s f path
    (motive := fun loop => ∀ it d r, Onward c d → Ahead c (loop it d r))
  · frame_admissible
  intro loop ih it d r h
  dsimp only
  continues
  all_goals exact ih _ _ _ (by assumption)

private theorem widens (h : Onward c d) : Ahead c (Cover.expand cover s f r path d) := by
  have loop := fun it r => widens_loop (cover := cover) (s := s) (f := f) (path := path) it d r h
  unfold Cover.expand
  continues
  exact loop _ _
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine widens ?_); assumption))

private theorem crosses_on : ∀ st d r, Onward c d →
    Ahead c (Cover.reach_loop1 st cover g s f path d r) := by
  apply Cover.reach_loop1.fixpoint_induct cover g s f path
    (motive := fun loop => ∀ st d r, Onward c d → Ahead c (loop st d r))
  · frame_admissible
  intro loop ih st d r h
  dsimp only
  continues
  exact ih _ _ _ (by assumption)

private theorem reaches {m : graph.Instance × graph.Node} (h : Onward c d) :
    Ahead c (Cover.reach cover g s f m path d) := by
  have loop := fun st e r h => crosses_on (c := c) (cover := cover) (g := g) (s := s) (f := f)
    (path := path) st e r h
  unfold Cover.reach
  continues
  exact loop _ _ _ (by assumption)

/-- The choices of a waiting reference. They hold every namespace that its row reaches. -/
private theorem choices (aligned : Aligned s.properties) (table : Aligned f.offered)
    (run : Cover.options cover g s f i path c = .ok (r,d)) : Onward c d ∧
      (path ≠ .Ordinary → ∀ a, f.summaries.val[i.val]? = some a →
        (a.direct ≠ .Pending → r.ids.val = []) ∧
        (a.direct = .Pending → a.transparent = true → a.has_input = false → ∀ n, a.row = some n →
          Fit d → ∀ D : graph.Instance → graph.Instance → Prop,
            (∀ x ∈ d.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
            ∀ k, Reach g (world g s f) true (sight path) D i n k → k ∈ r.ids.val)) := by
  unfold Cover.options at run
  obtain ⟨a,sum,run⟩ := returned run
  have sum := summary_iff.mp sum
  have bare : ∀ {z : agreement.Set} {e}, agreement.Set.empty = .ok z →
      (.ok (z,c) : Result _) = .ok (r,e) → r.ids.val = [] ∧ e = c := by
    intro z e make same
    cases Result.ok_injective same
    exact ⟨(good_empty make).2,rfl⟩
  split at run
  case isFalse opaque_ =>
    obtain ⟨z,make,run⟩ := returned run
    obtain ⟨none_,same⟩ := bare make run
    subst same
    refine ⟨.refl,fun _ a' read => ?_⟩
    cases Option.some.inj (read.symm.trans sum)
    exact ⟨fun _ => none_,fun _ clear => absurd clear opaque_⟩
  split at run
  next input =>
    obtain ⟨z,make,run⟩ := returned run
    obtain ⟨none_,same⟩ := bare make run
    subst same
    refine ⟨.refl,fun _ a' read => ?_⟩
    cases Option.some.inj (read.symm.trans sum)
    exact ⟨fun _ => none_,fun _ _ no => absurd input (by simp [no])⟩
  obtain ⟨v,kind,run⟩ := returned run
  have kind : path ≠ .Ordinary → v = a.direct := by
    intro plain
    cases path <;> first
      | exact absurd rfl plain
      | exact (Result.ok_injective kind).symm
  have quiet : v ≠ .Pending → ∀ {z : agreement.Set}, agreement.Set.empty = .ok z →
      (.ok (z,c) : Result _) = .ok (r,d) → Onward c d ∧
      (path ≠ .Ordinary → ∀ a, f.summaries.val[i.val]? = some a →
        (a.direct ≠ .Pending → r.ids.val = []) ∧
        (a.direct = .Pending → a.transparent = true → a.has_input = false → ∀ n, a.row = some n →
          Fit d → ∀ D : graph.Instance → graph.Instance → Prop,
            (∀ x ∈ d.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
            ∀ k, Reach g (world g s f) true (sight path) D i n k → k ∈ r.ids.val)) := by
    intro settled z make run
    obtain ⟨none_,same⟩ := bare make run
    subst same
    refine ⟨.refl,fun plain a' read => ?_⟩
    cases Option.some.inj (read.symm.trans sum)
    exact ⟨fun _ => none_,fun wait => absurd ((kind plain).trans wait) settled⟩
  cases v with
  | Known | Runtime | Value | Failure =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨z,make,run⟩ := returned run
    exact quiet (by simp) make run
  | Pending =>
    simp only [bind_ok,↓reduceIte] at run
    cases row : a.row with
    | none =>
      simp only [row] at run
      obtain ⟨z,make,run⟩ := returned run
      obtain ⟨none_,same⟩ := bare make run
      subst same
      refine ⟨.refl,fun _ a' read => ?_⟩
      cases Option.some.inj (read.symm.trans sum)
      exact ⟨fun _ => none_,fun _ _ _ n at_ => by rw [row] at at_; cases at_⟩
    | some n =>
      simp only [row] at run
      obtain ⟨⟨t,c1⟩,walk,run⟩ := returned run
      obtain ⟨e,_,run⟩ := returned run
      obtain ⟨⟨f1,c2,t1⟩,native,run⟩ := returned run
      have native : f1 = f ∧ c2 = c1 ∧ t1.ids = t.ids := by
        cases term : e.term <;> simp only [term] at native <;>
          try (cases Result.ok_injective native; exact ⟨rfl,rfl,rfl⟩)
        obtain ⟨t2,add,native⟩ := returned native
        cases Result.ok_injective native
        refine ⟨rfl,rfl,?_⟩
        split at add
        · obtain ⟨⟨_,_⟩,from_,add⟩ := returned add
          cases Result.ok_injective add
          unfold agreement.Set.runtime_from at from_
          split at from_
          · split at from_
            · cases Result.ok_injective from_
              rfl
            · obtain ⟨_,_,from_⟩ := returned from_
              split at from_ <;> cases Result.ok_injective from_ <;> rfl
          · cases Result.ok_injective from_
            rfl
        · cases Result.ok_injective add
          rfl
      obtain ⟨⟨z,c3⟩,wide,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨one,two,three⟩ := native
      subst one two
      refine ⟨(reaches .refl _ walk).trans (widens .refl _ wide),fun plain a' read => ?_⟩
      cases Option.some.inj (read.symm.trans sum)
      refine ⟨fun no => absurd (kind plain).symm no,
        fun _ _ _ m at_ fit D sub k ⟨b,path_,next⟩ => ?_⟩
      cases Option.some.inj (at_.symm.trans row)
      obtain ⟨_,_,all⟩ := reached aligned table plain walk
      obtain ⟨_,on,deps,more⟩ := expanded plain wide
      have hit := all (on.fit fit) D (fun x mem => sub x (on.deps x mem)) b path_
      rw [← three] at hit
      exact more fit b hit k (sub b (deps b hit) k next)

/-- The body holds whatever a target of a level names under these namespaces. -/
def Names (g : graph.Graph) (s : scope.Scopes) (f : Facts)
    (D : graph.Instance → graph.Instance → Prop) (i : graph.Instance) (t : graph.Node)
    (k : graph.Instance) : Prop :=
  ∃ q, f.references.val[t.val]? = some q ∧
    (q.open = .Provider k ∨ q.open = .Pending ∧ Reach g (world g s f) true true D i t k)

private theorem gathers (aligned : Aligned s.properties) (table : Aligned f.offered)
    (i : graph.Instance) : ∀ it c x, ∀ xs, Rest it xs → Good x →
    Returns (fun p => Good p.1 ∧ (∀ b ∈ x.ids.val, b ∈ p.1.ids.val) ∧ Onward c p.2 ∧
      (∀ t ∈ xs, ∃ q, f.references.val[t.val]? = some q) ∧ (Fit p.2 →
        ∀ D : graph.Instance → graph.Instance → Prop,
          (∀ x ∈ p.2.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
          ∀ t ∈ xs, ∀ k, Names g s f D i t k → k ∈ p.1.ids.val))
      (Cover.openings_loop it cover g s f i c x) := by
  apply Cover.openings_loop.fixpoint_induct cover g s f i
    (motive := fun loop => ∀ it c x, ∀ xs, Rest it xs → Good x →
      Returns (fun p => Good p.1 ∧ (∀ b ∈ x.ids.val, b ∈ p.1.ids.val) ∧ Onward c p.2 ∧
        (∀ t ∈ xs, ∃ q, f.references.val[t.val]? = some q) ∧ (Fit p.2 →
          ∀ D : graph.Instance → graph.Instance → Prop,
            (∀ x ∈ p.2.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
            ∀ t ∈ xs, ∀ k, Names g s f D i t k → k ∈ p.1.ids.val)) (loop it c x))
  · frame_admissible
  intro loop ih it c x xs rest good p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨t,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨good,fun _ h => h,.refl,nofun,fun _ _ _ => nofun⟩
  subst some_ eq
  obtain ⟨q,ref,run⟩ := returned run
  have ref := reference_iff.mp ref
  have stored : ∀ {ys : List graph.Node}, (∀ t ∈ ys, ∃ q, f.references.val[t.val]? = some q) →
      ∀ a ∈ t::ys, ∃ q, f.references.val[a.val]? = some q := by
    intro ys all a hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨q,ref⟩
    · exact all a hit
  have silent : (∀ k, q.open ≠ .Provider k) → q.open ≠ .Pending → loop j c x = .ok p →
      Good p.1 ∧ (∀ b ∈ x.ids.val, b ∈ p.1.ids.val) ∧ Onward c p.2 ∧
        (∀ a ∈ t::ys, ∃ q, f.references.val[a.val]? = some q) ∧ (Fit p.2 →
          ∀ D : graph.Instance → graph.Instance → Prop,
            (∀ x ∈ p.2.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
            ∀ a ∈ t::ys, ∀ k, Names g s f D i a k → k ∈ p.1.ids.val) := by
    intro one two run
    obtain ⟨last,keep,on,reads,all⟩ := ih j c x ys later good p run
    refine ⟨last,keep,on,stored reads,fun fit D sub a hit k names => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · obtain ⟨q',read,eq | ⟨eq,_⟩⟩ := names <;> cases Option.some.inj (read.symm.trans ref)
      · exact (one k eq).elim
      · exact (two eq).elim
    · exact all fit D sub a hit k names
  cases kind : q.open with
  | Invalid | Parameter | Missing | Private =>
    simp only [kind] at run
    exact silent (by simp [kind]) (by simp [kind]) run
  | Provider b =>
    simp only [kind] at run
    obtain ⟨x1,add,run⟩ := returned run
    obtain ⟨good1,mem,_⟩ := good.add add
    obtain ⟨last,keep,on,reads,all⟩ := ih j c x1 ys later good1 p run
    refine ⟨last,fun a hit => keep a ((mem a).mpr (.inl hit)),on,stored reads,
      fun fit D sub a hit k names => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · obtain ⟨q',read,eq | ⟨eq,_⟩⟩ := names <;> cases Option.some.inj (read.symm.trans ref)
      · cases kind.symm.trans eq
        exact keep _ ((mem _).mpr (.inr rfl))
      · cases kind.symm.trans eq
    · exact all fit D sub a hit k names
  | Pending =>
    simp only [kind] at run
    obtain ⟨⟨z,c1⟩,walk,run⟩ := returned run
    obtain ⟨⟨y,c2⟩,wide,run⟩ := returned run
    obtain ⟨⟨_,x1⟩,join,run⟩ := returned run
    obtain ⟨_,on1,found⟩ := spread aligned table (by simp) walk wide
    obtain ⟨good1,mem,_⟩ := good.include join
    obtain ⟨last,keep,on,reads,all⟩ := ih j c2 x1 ys later good1 p run
    refine ⟨last,fun a hit => keep a ((mem a).mpr (.inl hit)),on1.trans on,stored reads,
      fun fit D sub a hit k names => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · obtain ⟨q',read,eq | ⟨_,reach⟩⟩ := names <;> cases Option.some.inj (read.symm.trans ref)
      · cases kind.symm.trans eq
      · exact keep k ((mem k).mpr (.inr
          (found (on.fit fit) D (fun x mem => sub x (on.deps x mem)) k reach)))
    · exact all fit D sub a hit k names

/-- The providers that a cover finds for the targets of a level. -/
private theorem gathered (aligned : Aligned s.properties) (table : Aligned f.offered)
    (run : Cover.openings cover g s f i c = .ok (r,d)) : Good r ∧ Onward c d ∧
      (∀ t, Target g i t → ∃ q, f.references.val[t.val]? = some q) ∧ (Fit d →
        ∀ D : graph.Instance → graph.Instance → Prop,
          (∀ x ∈ d.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
          ∀ t, Target g i t → ∀ k, Names g s f D i t k → k ∈ r.ids.val) := by
  unfold Cover.openings at run
  obtain ⟨z,make,run⟩ := returned run
  obtain ⟨a,body,run⟩ := returned run
  obtain ⟨items,row,run⟩ := returned run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨v,stored,same⟩ := SourceRecording.items_read row
  have body := (Admit.body_iff ..).mp body
  have rest : Rest it v.val := by
    cases Result.ok_injective iter
    rw [← same]
    exact rest_start _
  have member : ∀ t, Target g i t → t ∈ v.val := by
    rintro t ⟨a',v',read,rows,hit⟩
    cases Option.some.inj (read.symm.trans body)
    cases Option.some.inj (rows.symm.trans stored)
    exact hit
  obtain ⟨last,_,on,reads,all⟩ :=
    gathers aligned table i it c z v.val rest (good_empty make).1 (r,d) run
  exact ⟨last,on,fun t target => reads t (member t target),
    fun fit D sub t target => all fit D sub t (member t target)⟩

/-- The sets of a body hold what its row and its targets find, as long as the
namespaces of the bodies in `deps` stay within `dir`. -/
structure Tight (g : graph.Graph) (s : scope.Scopes) (f : Facts)
    (dir : graph.Instance → graph.Instance → Prop) (i : graph.Instance)
    (deps : List graph.Instance) (alt : Alternatives) : Prop where
  row : ∀ D : graph.Instance → graph.Instance → Prop, (∀ x ∈ deps, ∀ k, D x k → dir x k) →
    ∀ a n, f.summaries.val[i.val]? = some a → a.direct = .Pending → a.row = some n →
      ∀ k, Reach g (world g s f) true false D i n k → k ∈ alt.direct.ids.val
  targets : ∀ D : graph.Instance → graph.Instance → Prop, (∀ x ∈ deps, ∀ k, D x k → dir x k) →
    ∀ t, Target g i t → ∀ k, Names g s f D i t k → k ∈ alt.opens.ids.val

/-- One refinement closes the sets of the body and changes no others. -/
theorem refined {grown : Bool} {next : Cover} {k : Usize} {alt : Alternatives}
    (aligned : Aligned s.properties) (table : Aligned f.offered)
    (bare : ∀ a, f.summaries.val[i.val]? = some a → a.direct = .Pending →
      a.transparent = true ∧ a.has_input = false)
    (seat : scope.Scopes.place s i = .ok (some k)) (read : cover.levels.val[k.val]? = some alt)
    (good : Good alt.direct ∧ Good alt.opens)
    (run : Cover.refine cover g s f i c = .ok (grown,next,d)) : Onward c d ∧
      (∀ t, Target g i t → ∃ q, f.references.val[t.val]? = some q) ∧
      ∃ new, next.levels = RustM3.write cover.levels k new ∧ Good new.direct ∧ Good new.opens ∧
        (∀ b ∈ alt.direct.ids.val, b ∈ new.direct.ids.val) ∧
        (grown = false → new.direct.ids = alt.direct.ids) ∧
        (∀ a, f.summaries.val[i.val]? = some a → a.direct ≠ .Pending →
          ∀ b ∈ new.direct.ids.val, b ∈ alt.direct.ids.val) ∧
        (Fit d → Tight g s f (Dir cover s f) i d.dependencies.val new) := by
  unfold Cover.refine at run
  obtain ⟨⟨o,c1⟩,first,run⟩ := returned run
  obtain ⟨⟨p,c2⟩,second,run⟩ := returned run
  obtain ⟨⟨q,c3⟩,third,run⟩ := returned run
  obtain ⟨_,on1,reads,opens_⟩ := gathered aligned table first
  obtain ⟨on2,direct⟩ := choices aligned table second
  have on3 := (choices aligned table third).1
  obtain ⟨at_,found,run⟩ := returned run
  cases Result.ok_injective (found.symm.trans seat)
  have slot : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Alternatives)
      cover.levels.slice k = .ok (cover.levels.val[k.val]?,cover.levels.slice.set_opt k) :=
    RustM3.update _ _
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair,read] at run
  obtain ⟨⟨a,s1⟩,one,run⟩ := returned run
  obtain ⟨⟨b,s2⟩,two,run⟩ := returned run
  obtain ⟨⟨z,s3⟩,_,run⟩ := returned run
  obtain ⟨good1,mem1,_⟩ := good.2.include one
  obtain ⟨good2,mem2,still⟩ := good.1.include two
  have shape : next.levels = RustM3.write cover.levels k ⟨s2,s3,s1⟩ ∧ d = c3 ∧
      (grown = false → b = false) := by
    cases a with
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte] at run
      cases Result.ok_injective run
      exact ⟨rfl,rfl,nofun⟩
    | false =>
      cases b with
      | true =>
        simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
        cases Result.ok_injective run
        exact ⟨rfl,rfl,nofun⟩
      | false =>
        simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
        cases Result.ok_injective run
        exact ⟨rfl,rfl,fun _ => rfl⟩
  obtain ⟨levels,same,flag⟩ := shape
  subst same
  refine ⟨(on1.trans on2).trans on3,reads,_,levels,good2,good1,
    fun b hit => (mem2 b).mpr (.inl hit),fun no => still (flag no),?_,fun fit => ⟨?_,?_⟩⟩
  · intro a sum final b hit
    rcases (mem2 b).mp hit with old | new
    · exact old
    · rw [(direct (by simp) a sum).1 final] at new
      exact absurd new List.not_mem_nil
  · intro D sub a n sum wait row k' reach
    obtain ⟨clear,input⟩ := bare a sum wait
    exact (mem2 k').mpr (.inr ((direct (by simp) a sum).2 wait clear input n row (on3.fit fit) D
      (fun x mem => sub x (on3.deps x mem)) k' reach))
  · intro D sub t target k' names
    exact (mem1 k').mpr (.inr (opens_ ((on2.trans on3).fit fit) D
      (fun x mem => sub x ((on2.trans on3).deps x mem)) t target k' names))

end RustM4.Configured.SourceAnswering
