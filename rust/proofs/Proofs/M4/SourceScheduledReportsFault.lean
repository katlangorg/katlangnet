import Proofs.M4.SourceScheduledReportsSight

/-! The verdict about the source of a fault, and the table that gives every
faulty expression its last fault. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution
open katlang_kernel.«structure».deferred (View Place Shape Question)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {site i : graph.Instance}
  {n : graph.Node} {x : Place}

private abbrev Steps (m : Nat) (x : walk.Pending graph.Name) : Prop :=
  SourceScheduledSettlement.Stack (fun _ => True) m x

private theorem path_loop (v : Sight g p s f) : ∀ h (n : graph.Node) (x : walk.Pending graph.Name) (m : Nat),
    h + m ≤ 1024 → Tall g h n → Steps m x →
    «structure».deferred.Facts.fixed_loop0 p x n ⦃ z a => Steps 1024 z ∧ Written g a ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ t; cases t
  | succ h ih =>
    intro n x m le t stack
    have whole : Written g n := t.weaken (by omega)
    obtain ⟨e,read,_⟩ := whole.sound
    rw [«structure».deferred.Facts.fixed_loop0.eq_def,(Admit.expr_iff ..).mpr (ahead v.nodes read),bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => exact returns rfl ⟨stack.weaken (by omega),whole⟩
      | none =>
        step with push_runs stack (by have := SourceScheduledSettlement.small_max; omega) trivial as ⟨z,ok⟩
        step with v.plain h r (by omega) down as ⟨a,low⟩
        exact ih a z (m+1) (by omega) low ok
    all_goals exact returns rfl ⟨stack.weaken (by omega),whole⟩

private theorem step_runs {x : walk.Pending graph.Name} (h : Steps 1024 x) :
    «structure».deferred.take_step x
      ⦃ r => Steps 1024 r.2 ∧ ∀ y, r.1 = some y → r.2.cursor.val + 1 = x.cursor.val ⦄ := by
  unfold «structure».deferred.take_step
  refine via (fun r : Option graph.Name × walk.Pending graph.Name =>
    Steps 1024 r.2 ∧ ∀ y, r.1 = some y → r.2.cursor.val + 1 = x.cursor.val) ?_ ?_
  · obtain ⟨⟨o,z⟩,run,ok,less⟩ := finishes (pop_runs h)
    exact returns run ⟨ok,fun y hit => (less y hit).2⟩
  · rintro ⟨o,z⟩ ok
    cases o <;> exact returns rfl ok

private abbrev Trip := Question × Place × Option Bool × Bool

private theorem unhidden (view : View) (early : view ≠ .Completed) (y : Place) :
    «structure».deferred.hidden p s view y = .ok false := by
  cases view
  case Completed => exact absurd rfl early
  all_goals simp only [«structure».deferred.hidden,bind_ok,Bool.false_eq_true,↓reduceIte]

private theorem loops_run (v : Sight g p s f) (one : site.val < g.bodies.val.length) (unused target : Bool)
    (view : View) (early : view ≠ .Completed) (q : Question) (plain : q ≠ .Missing) :
    (∀ r (next : Option graph.Name) (x : walk.Pending graph.Name) (y : Place)
      (o : Option Bool) (b : Bool), Sits g y → Steps 1024 x → (∀ m, next = some m → x.cursor.val < r) →
      «structure».deferred.Facts.fixed_loop1 next f p s site q unused target view x y o b
        ⦃ (z : Trip) => Sits g z.2.1 ⦄) ∧
    (∀ r (next : Option graph.Name) (x : walk.Pending graph.Name) (y : Place)
      (o : Option Bool) (b : Bool), Sits g y → Steps 1024 x → (∀ m, next = some m → x.cursor.val < r) →
      «structure».deferred.Facts.fixed_loop2 next f p s site q unused target view x y o b
        ⦃ (z : Trip) => Sits g z.2.1 ⦄) := by
  constructor
  all_goals
    intro r
    induction r with
    | zero =>
      intro next x y o b at_ stack less
      cases next with
      | some m => exact absurd (less m rfl) (Nat.not_lt_zero _)
      | none =>
        first
          | rw [«structure».deferred.Facts.fixed_loop1.eq_def]
          | rw [«structure».deferred.Facts.fixed_loop2.eq_def]
        exact returns rfl at_
    | succ r ih =>
      intro next x y o b at_ stack less
      first
        | rw [«structure».deferred.Facts.fixed_loop1.eq_def]
        | rw [«structure».deferred.Facts.fixed_loop2.eq_def]
      cases next with
      | none => exact returns rfl at_
      | some m =>
        dsimp only
        have quiet := fun y => unhidden (p := p) (s := s) view early y
        refine via _ (written_of v one unused at_ view early) (fun o sits => ?_)
        refine via (fun z : Trip => z.1 = q ∧ Sits g z.2.1) ?_ ?_
        · cases o with
          | none => exact returns rfl ⟨rfl,at_⟩
          | some y =>
            have low := sits y rfl
            cases b with
            | false =>
              simp only [Bool.false_eq_true,↓reduceIte]
              refine via _ (member_runs v.ground y.body m) (fun o picked => ?_)
              cases o with
              | none => exact returns rfl ⟨rfl,at_⟩
              | some z =>
                simp only [bind_ok,uncurry_apply_pair]
                refine via _ (placed v (picked z rfl)) (fun c ok => ?_)
                exact returns rfl ⟨rfl,ok⟩
            | true =>
              simp only [quiet,bind_ok,Bool.false_eq_true,↓reduceIte]
              refine via _ (member_runs v.ground y.body m) (fun o picked => ?_)
              cases o with
              | none => exact returns rfl ⟨rfl,at_⟩
              | some z =>
                refine via (fun r : Question × Bool => r.1 = q) ?_ ?_
                · cases q <;> first | exact absurd rfl plain |
                    (simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
                     exact (WP.spec_ok _).mpr rfl)
                rintro ⟨q2,c2⟩ eq
                change q2 = q at eq
                subst eq
                refine via _ (placed v (picked z rfl)) (fun c ok => ?_)
                exact returns rfl ⟨rfl,ok⟩
        · rintro ⟨q,c,z,b⟩ ⟨same,ok⟩
          cases same
          simp only [uncurry_apply_pair]
          split
          · refine via _ (step_runs stack) ?_
            rintro ⟨n,t⟩ ⟨rest,fall⟩
            simp only [uncurry_apply_pair]
            refine ih n t c z b ok rest fun m hit => ?_
            have last : t.cursor.val + 1 = x.cursor.val := fall m hit
            have := less _ rfl
            omega
          · exact ih none x c z b ok stack (by simp)

/-- The questions about a written path are answered. -/
theorem Sight.fixed (v : Sight g p s f) (one : site.val < g.bodies.val.length) (at_ : Written g n)
    (q0 : Question) (early : q0 = .Receiver ∨ q0 = .ClosedMiss ∨ q0 = .Declaration) :
    «structure».deferred.Facts.fixed f p s site n q0 ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.fixed
  refine via _ (level_runs v.ground one) (fun l _ => ?_)
  split
  · exact returns rfl trivial
  refine via (fun _ : Bool => True) ?_ (fun unused _ => ?_)
  · unfold scope.deferred.Scopes.independent
    refine via _ (level_runs v.ground one) (fun l _ => ?_)
    split
    · exact returns rfl trivial
    simp only [lift,bind_ok,fetch,deref_val]
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial
  refine via (fun _ : Bool => True) (by rcases early with rfl | rfl | rfl <;> exact returns rfl trivial)
    (fun b0 _ => ?_)
  refine via (fun w : View => w ≠ .Completed)
    (by rcases early with rfl | rfl | rfl <;> exact returns rfl (by simp)) (fun view first => ?_)
  have other : q0 ≠ .Missing := by rcases early with rfl | rfl | rfl <;> simp
  refine via _ (stack_new (fun _ : graph.Name => True)) (fun x stack => ?_)
  refine via (fun m => Written g m) (v.plain 1024 n le_rfl at_) (fun a low => ?_)
  refine via (fun r : walk.Pending graph.Name × graph.Node => Steps 1024 r.1 ∧ Written g r.2) ?_ ?_
  · obtain ⟨⟨z,b⟩,run,ok⟩ := finishes (path_loop v 1024 a x 0 le_rfl low stack)
    exact returns run ok
  rintro ⟨x,a⟩ ⟨stack,low⟩
  simp only [uncurry_apply_pair]
  refine via _ (expr_runs (v.wide low)) (fun e ok => ?_)
  -- The end of a path from any stored place.
  have final : ∀ y : Place, Sits g y → ∀ (q : Question) (b : Bool),
      WP.spec (do
        let o ← «structure».deferred.Facts.written f p s site y unused view
        match o with
        | none => .ok false
        | some last =>
          if b then do
            let b1 ← «structure».deferred.hidden p s view last
            if b1 then .ok false
            else do
              let b2 ← match q with
                | «structure».deferred.Question.Receiver => .ok false
                | «structure».deferred.Question.ClosedMiss => .ok false
                | «structure».deferred.Question.Declaration => .ok true
                | «structure».deferred.Question.Target => .ok true
                | «structure».deferred.Question.Missing => .ok false
                | «structure».deferred.Question.Opened => .ok false
              if b2 then «structure».deferred.signature p s site last else .ok true
          else do
            let b1 ← match q with
              | «structure».deferred.Question.Receiver => .ok false
              | «structure».deferred.Question.ClosedMiss => .ok false
              | «structure».deferred.Question.Declaration => .ok true
              | «structure».deferred.Question.Target => .ok true
              | «structure».deferred.Question.Missing => .ok false
              | «structure».deferred.Question.Opened => .ok false
            if b1 then «structure».deferred.signature p s site last else .ok true) (fun _ => True) := by
    intro y sits q b
    refine via _ (written_of v one unused sits view first) (fun o held => ?_)
    cases o with
    | none => exact returns rfl trivial
    | some last =>
      have sign := signed v one (held last rfl)
      have quiet := unhidden (p := p) (s := s) view first last
      cases b <;> cases q <;>
        simp only [quiet,bind_ok,Bool.false_eq_true,↓reduceIte] <;>
        first
          | exact returns rfl trivial
          | exact sign
  cases term : e.term
  case Read word =>
    dsimp only
    refine via _ (reference_runs v.held low) (fun r ok => ?_)
    have picked := ok.2.resolution
    cases way : r.resolution
    case Direct m =>
      rw [way] at picked
      dsimp only
      refine via _ (placed v picked) (fun y sits => ?_)
      refine via _ (step_runs stack) ?_
      rintro ⟨next,z⟩ ⟨rest,_⟩
      simp only [uncurry_apply_pair]
      refine via _ ((loops_run v one unused _ view first q0 other).1 (z.cursor.val+1) next z y none true sits rest
        (fun _ _ => Nat.lt_succ_self _)) ?_
      rintro ⟨q,c,o,b⟩ ok
      simp only [uncurry_apply_pair]
      cases o with
      | none => exact final c ok q b
      | some a => exact returns rfl trivial
    case Missing =>
      dsimp only
      refine via (fun b : Bool => b = false)
        (by rcases early with rfl | rfl | rfl <;> exact returns rfl rfl) (fun b none => ?_)
      subst none
      exact returns rfl trivial
    all_goals exact returns rfl trivial
  case Block i =>
    have inside : i.val < g.bodies.val.length := by
      have := ok.2
      rw [term] at this
      exact v.same.fixed.length ▸ this
    dsimp only
    refine via (fun y => Sits g y) ?_ (fun y sits => ?_)
    · unfold «structure».deferred.Place.block
      refine via _ (level_runs v.ground inside) (fun l level => ?_)
      cases up : l.parent with
      | none => exact returns rfl ⟨inside,inside⟩
      | some o =>
        refine returns rfl ⟨inside,?_⟩
        cases v.ground.climb i inside with
        | up read rest =>
          cases Option.some.inj (level.1.symm.trans read)
          rw [up] at rest
          exact Climb.inside v.ground rest
    refine via _ (step_runs stack) ?_
    rintro ⟨next,z⟩ ⟨rest,_⟩
    simp only [uncurry_apply_pair]
    refine via _ ((loops_run v one unused _ view first q0 other).2 (z.cursor.val+1) next z y none true sits rest
      (fun _ _ => Nat.lt_succ_self _)) ?_
    rintro ⟨q,c,o,b⟩ ok
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact final c ok q b
    | some a => exact returns rfl trivial
  all_goals
    first
      | exact returns rfl trivial
      | (dsimp only; split <;> exact returns rfl trivial)

private theorem bindings (v : Sight g p s f) {k : Nat} {o : Option graph.Instance} (up : Climb s k o) :
    ∀ b, «structure».deferred.fixed_bindings_loop o p s b ⦃ _ => True ⦄ := by
  induction up with
  | top k =>
    intro b
    rw [«structure».deferred.fixed_bindings_loop.eq_def]
    exact returns rfl trivial
  | @up k i l read rest ih =>
    intro b
    have low := Climb.inside v.ground (.up read rest)
    have here := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
    rw [«structure».deferred.fixed_bindings_loop.eq_def]
    dsimp only
    refine via (fun _ => True) ?_ fun b _ => ?_
    · unfold scope.deferred.Scopes.fixed_binding
      rw [here,bind_ok]
      split
      · exact returns rfl trivial
      refine via _ (v.body low) fun a _ => ?_
      choices
    split
    · rw [here,bind_ok]
      exact ih b
    · rw [«structure».deferred.fixed_bindings_loop.eq_def]
      exact returns rfl trivial

/-- Whether the written source of a fault keeps its meaning. -/
theorem Sight.declaration_runs (v : Sight g p s f) (one : site.val < g.bodies.val.length)
    (at_ : Written g n) (needed : Bool) :
    «structure».deferred.Facts.fixed_declaration f p s site n needed ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.fixed_declaration
  refine via (fun _ : Bool => True) ?_ (fun unused _ => ?_)
  · unfold scope.deferred.Scopes.independent
    refine via _ (level_runs v.ground one) (fun l _ => ?_)
    split
    · exact returns rfl trivial
    simp only [lift,bind_ok,fetch,deref_val]
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial
  split
  · exact returns rfl trivial
  split
  · unfold «structure».deferred.fixed_bindings
    refine via _ (bindings v (v.ground.climb site one) true) fun b _ => ?_
    split
    · exact v.fixed one at_ _ (.inr (.inr rfl))
    · exact returns rfl trivial
  · exact v.fixed one at_ _ (.inr (.inr rfl))

end RustM4.Configured.SourceScheduledReports
