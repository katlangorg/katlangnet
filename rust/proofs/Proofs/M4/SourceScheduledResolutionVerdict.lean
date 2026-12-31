import Proofs.M4.SourceScheduledResolutionSeek
import Proofs.M4.SourceScheduledResolutionOrder

/-! The pass over the opened paths of deferred regions. It changes one mark of
a level and keeps everything that later stages read. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d k : Nat}
  {site i : graph.Instance} {n : graph.Node} {p : prelude.Prelude} {x : «structure».deferred.Place}

private abbrev Steps (m : Nat) (x : walk.Pending graph.Name) : Prop :=
  SourceScheduledSettlement.Stack (fun _ => True) m x

private theorem path_loop : ∀ h (n : graph.Node) (x : walk.Pending graph.Name) (m : Nat),
    h + m ≤ 1024 → Tall g h n → Steps m x →
    «structure».deferred.Facts.fixed_loop0 g x n ⦃ z a => Steps 1024 z ∧ Written g a ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ t; cases t
  | succ h ih =>
    intro n x m le t stack
    have whole : Written g n := t.weaken (by omega)
    obtain ⟨e,read,_⟩ := whole.sound
    rw [«structure».deferred.Facts.fixed_loop0.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => exact returns rfl ⟨stack.weaken (by omega),whole⟩
      | none =>
        step with push_runs stack (by have := SourceScheduledSettlement.small_max; omega) trivial as ⟨z,ok⟩
        step with plain_tall (by omega) down as ⟨a,low⟩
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

private abbrev Tour := «structure».deferred.Question × «structure».deferred.Place × Option Bool × Bool

/-- What a step along the path starts from. -/
structure Path (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (p : prelude.Prelude)
    (d : Nat) (site : graph.Instance) : Prop where
  ground : Ground g s d
  small : d ≤ 1024
  deep : Deep g s
  stored : Stored g s p
  held : Held g f
  same : f.prelude = p
  room : g.bodies.val.length < Usize.max
  inside : site.val < g.bodies.val.length

private theorem loops_run (w : Path g s f p d site) (unused target : Bool) :
    (∀ r (next : Option graph.Name) (x : walk.Pending graph.Name) (y : «structure».deferred.Place)
      (o : Option Bool) (b : Bool), Sits g y → Steps 1024 x → (∀ m, next = some m → x.cursor.val < r) →
      «structure».deferred.Facts.fixed_loop1 next f g s site .Opened unused target .Written x y o b
        ⦃ (z : Tour) => Sits g z.2.1 ⦄) ∧
    (∀ r (next : Option graph.Name) (x : walk.Pending graph.Name) (y : «structure».deferred.Place)
      (o : Option Bool) (b : Bool), Sits g y → Steps 1024 x → (∀ m, next = some m → x.cursor.val < r) →
      «structure».deferred.Facts.fixed_loop2 next f g s site .Opened unused target .Written x y o b
        ⦃ (z : Tour) => Sits g z.2.1 ⦄) := by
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
        refine via _ (written_runs w.ground w.small w.deep w.stored w.held w.same w.room w.inside
          unused at_) (fun o sits => ?_)
        refine via (fun z : Tour => z.1 = .Opened ∧ Sits g z.2.1) ?_ ?_
        · cases o with
          | none => exact returns rfl ⟨rfl,at_⟩
          | some y =>
            have low := sits y rfl
            cases b with
            | false =>
              simp only [Bool.false_eq_true,↓reduceIte]
              refine via _ (member_runs w.ground y.body m) (fun o picked => ?_)
              cases o with
              | none => exact returns rfl ⟨rfl,at_⟩
              | some z =>
                simp only [bind_ok,uncurry_apply_pair]
                refine via _ (place_runs w.ground w.stored (picked z rfl)) (fun c ok => ?_)
                exact returns rfl ⟨rfl,ok⟩
            | true =>
              simp only [↓reduceIte,«structure».deferred.hidden,bind_ok,Bool.false_eq_true]
              refine via _ (member_runs w.ground y.body m) (fun o picked => ?_)
              cases o with
              | none => exact returns rfl ⟨rfl,at_⟩
              | some z =>
                simp only [uncurry_apply_pair]
                refine via _ (place_runs w.ground w.stored (picked z rfl)) (fun c ok => ?_)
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

/-- The question about one opened path is answered. -/
theorem fixed_runs (w : Path g s f p d site) (at_ : Written g n) :
    «structure».deferred.Facts.fixed f g s site n .Opened ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.fixed
  refine via _ (level_runs w.ground w.inside) (fun l _ => ?_)
  split
  · exact returns rfl trivial
  refine via (fun _ : Bool => True) ?_ (fun unused _ => ?_)
  · unfold scope.deferred.Scopes.independent
    refine via _ (level_runs w.ground w.inside) (fun l _ => ?_)
    split
    · exact returns rfl trivial
    simp only [lift,bind_ok,fetch,deref_val]
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial
  simp only [bind_ok]
  refine via _ (stack_new (fun _ : graph.Name => True)) (fun x stack => ?_)
  refine via _ (plain_runs at_) (fun a low => ?_)
  refine via (fun r : walk.Pending graph.Name × graph.Node => Steps 1024 r.1 ∧ Written g r.2) ?_ ?_
  · obtain ⟨⟨z,b⟩,run,ok⟩ := finishes (path_loop 1024 a x 0 le_rfl low stack)
    exact returns run ok
  rintro ⟨x,a⟩ ⟨stack,low⟩
  simp only [uncurry_apply_pair]
  refine via _ (expr_runs low) (fun e ok => ?_)
  -- The end of a path from any stored place.
  have final : ∀ y : «structure».deferred.Place, Sits g y → ∀ (q : «structure».deferred.Question) (b : Bool),
      WP.spec (do
        let o ← «structure».deferred.Facts.written f g s site y unused .Written
        match o with
        | none => .ok false
        | some last =>
          if b then do
            let b1 ← «structure».deferred.hidden g s .Written last
            if b1 then .ok false
            else do
              let b2 ← match q with
                | «structure».deferred.Question.Receiver => .ok false
                | «structure».deferred.Question.ClosedMiss => .ok false
                | «structure».deferred.Question.Declaration => .ok true
                | «structure».deferred.Question.Target => .ok true
                | «structure».deferred.Question.Missing => .ok false
                | «structure».deferred.Question.Opened => .ok false
              if b2 then «structure».deferred.signature g s site last else .ok true
          else do
            let b1 ← match q with
              | «structure».deferred.Question.Receiver => .ok false
              | «structure».deferred.Question.ClosedMiss => .ok false
              | «structure».deferred.Question.Declaration => .ok true
              | «structure».deferred.Question.Target => .ok true
              | «structure».deferred.Question.Missing => .ok false
              | «structure».deferred.Question.Opened => .ok false
            if b1 then «structure».deferred.signature g s site last else .ok true) (fun _ => True) := by
    intro y sits q b
    refine via _ (written_runs w.ground w.small w.deep w.stored w.held w.same w.room w.inside
      unused sits) (fun o held => ?_)
    cases o with
    | none => exact returns rfl trivial
    | some last =>
      have sign := signature_runs w.ground w.small w.inside (held last rfl)
      cases b <;> cases q <;>
        simp only [«structure».deferred.hidden,bind_ok,Bool.false_eq_true,↓reduceIte] <;>
        first
          | exact returns rfl trivial
          | exact sign
  cases term : e.term
  case Read word =>
    dsimp only
    refine via _ (reference_runs w.held low) (fun r ok => ?_)
    have picked := ok.2.resolution
    cases way : r.resolution
    case Missing =>
      simp only [↓reduceIte]
      refine via _ (truly (select_runs w.ground (w.ground.climb site w.inside) word .Lexical)) ?_
      intro o _
      choices
    case Direct m =>
      rw [way] at picked
      dsimp only
      refine via _ (place_runs w.ground w.stored picked) (fun y sits => ?_)
      refine via _ (step_runs stack) ?_
      rintro ⟨next,z⟩ ⟨rest,_⟩
      simp only [uncurry_apply_pair]
      refine via _ ((loops_run w unused _).1 (z.cursor.val+1) next z y none true sits rest
        (fun _ _ => Nat.lt_succ_self _)) ?_
      rintro ⟨q,c,o,b⟩ ok
      simp only [uncurry_apply_pair]
      cases o with
      | none => exact final c ok q b
      | some a => exact returns rfl trivial
    all_goals exact returns rfl trivial
  case Block i =>
    have inside : i.val < g.bodies.val.length := by
      have := ok.2
      rw [term] at this
      exact this
    dsimp only
    refine via (fun y => Sits g y) ?_ (fun y sits => ?_)
    · unfold «structure».deferred.Place.block
      refine via _ (level_runs w.ground inside) (fun l level => ?_)
      cases up : l.parent with
      | none => exact returns rfl ⟨inside,inside⟩
      | some o =>
        refine returns rfl ⟨inside,?_⟩
        cases w.ground.climb i inside with
        | up read rest =>
          cases Option.some.inj (level.1.symm.trans read)
          rw [up] at rest
          exact Climb.inside w.ground rest
    refine via _ (step_runs stack) ?_
    rintro ⟨next,z⟩ ⟨rest,_⟩
    simp only [uncurry_apply_pair]
    refine via _ ((loops_run w unused _).2 (z.cursor.val+1) next z y none true sits rest
      (fun _ _ => Nat.lt_succ_self _)) ?_
    rintro ⟨q,c,o,b⟩ ok
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact final c ok q b
    | some a => exact returns rfl trivial
  all_goals exact returns rfl trivial

end RustM4.Configured.SourceScheduledResolution
