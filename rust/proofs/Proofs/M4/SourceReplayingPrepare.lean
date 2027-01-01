import Proofs.M4.SourceReplayingArrange
import Proofs.M4.SourceReplayingResolve
import Proofs.M4.SourceReplayingSealing

/-! The preparation of a rewrite: the replay, the plans and the bundles. It returns for every
meter, after a choice and after an interrupted one. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceSelecting
open SourceSealing
open SourceScheduledRewriting (Titled)

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {W D : graph.Instance → Nat} {T L M N H P E B n a b : Nat} {ns : List Nat} {c d : signature.Selection} {m u : budget.Meter}
  {K : graph.Graph → budget.Meter → signature.origins.Directory → alloc.vec.Vec signature.origins.Cycle → Prop}

theorem asked_adds {q : signature.seal.Demand} (x : Asked g q) (e : Adds g h) : Asked h q := by
  have more := e.count
  obtain ⟨p,rfl⟩ := adds_listed e
  exact ⟨x.1,x.2.1,lt_of_lt_of_le x.2.2 more⟩

theorem neat_adds {q : signature.Use} (x : Neat g q) (e : Adds g h) : Neat h q := by
  refine ⟨?_,fun d ask => asked_adds (x.2 d ask) e⟩
  obtain ⟨p,rfl⟩ := adds_listed e
  exact x.1

theorem plan_adds {q : signature.seal.Plan} (x : Planned g q) (e : Adds g h) : Planned h q :=
  ⟨lt_of_lt_of_le x.1 e.count,lt_of_lt_of_le x.2.1 e.count,fun d mem => asked_adds (x.2.2 d mem) e⟩

/-- Where the list of a demand comes from when the closing steps write one. -/
def Demanding : Prop := ∀ (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
  (c d : signature.Selection) (m u : budget.Meter), sealing c g s f t m = .ok (d,u) →
    ∀ x ∈ d.system.uses.val, ∀ q, x.demand = some q → (∃ z ∈ c.system.uses.val, z.demand = some q) ∨
      .Known (.External q.patterns) ∈ c.system.signatures.val ∨ ∃ y, some y ∈ c.answers.val ∧ q.patterns = y.patterns

/-- What the preparation needs of the choice `c`. `n` bounds its forms, `a` its gates and `b` its reads. -/
structure Poised (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) (R : graph.Node → Prop)
    (W D : graph.Instance → Nat) (T L M N H P E B n a b : Nat) (ns : List Nat)
    (K : graph.Graph → budget.Meter → signature.origins.Directory → alloc.vec.Vec signature.origins.Cycle → Prop)
    (c : signature.Selection) (m : budget.Meter) : Prop where
  world : World g s f t R
  titled : Titled t g
  planted : Planted g s t R W
  furnished : Furnished g s t R D T
  steps : T + 1 < Usize.max
  first : ∀ i, s.order.val[0]? = some i → i.val < g.bodies.val.length
  good : Good g c
  sole : Inferring g c.system
  filed : Filed g t R W c.system
  scale : Scale g c.system L M N H P E B
  home : Worded g M N ns
  units : (c.system.units.val.flatMap fun v => v.val).Nodup
  inside : ∀ v ∈ c.system.units.val, ∀ k ∈ v.val, k.val < c.system.equations.val.length
  once : c.system.order.val.Nodup
  stored : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length
  room : Room c a b
  fit : a + 536870912 ≤ Usize.max
  space : b ≤ Usize.max
  alone : (c.system.equations.val.map fun e => e.owner).Nodup
  answers : c.answers.val.length = c.system.equations.val.length
  forms : Tabled c.forms (Headed g N H) n
  plans : ∀ x ∈ c.plans.val, Planned g x
  neat : ∀ x ∈ c.system.uses.val, Neat g x
  lists : g.patterns.val.length ≤ 4 * (P + g.bodies.val.length) + 10
  cap : m.failure = none →
    g.patterns.val.length + (m.max_storage.val - m.storage.val) + c.system.equations.val.length ≤ P
  entries : n + 7 * (m.max_work.val - m.work.val) ≤ E
  limit : m.max_storage.val ≤ H
  sealing : ∀ cs, Sealing g t c.system cs M N H P E B ns K
  start : signature.origins.Directory.new ⦃ i => K g m i c.cycles ⦄

/-- What it leaves, whether it ends or stops at a limit. -/
structure Rendered (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (W : graph.Instance → Nat)
    (T M N H P E B a b : Nat) (ns : List Nat) (c : signature.Selection) (m : budget.Meter) (h : graph.Graph)
    (d : signature.Selection) (u : budget.Meter) : Prop where
  adds : Adds g h
  later : Later m u
  home : Worded h M N ns
  frame : d = {c with
    system := {c.system with uses := d.system.uses, equations := d.system.equations, rows := d.system.rows}
    gates := d.gates, answers := d.answers, plans := d.plans, forms := d.forms, cycles := d.cycles, bundles := d.bundles}
  kept : d.system.equations.val.map (fun e => (e.owner,e.own,e.link)) =
    c.system.equations.val.map fun e => (e.owner,e.own,e.link)
  older : c.plans.val <+: d.plans.val
  drawn : ∀ x ∈ d.plans.val, x ∈ c.plans.val ∨ ∃ e ∈ c.system.equations.val, x.own = e.own ∧
    (x.parameters = e.own ∨ ∃ a, some a ∈ d.answers.val ∧ x.parameters = a.patterns)
  good : Good h d
  filed : Filed h t R W d.system
  room : Room d (a + 536870912) b
  plans : ∀ x ∈ d.plans.val, Planned h x
  neat : ∀ x ∈ d.system.uses.val, Neat h x
  asked : ∀ x ∈ d.system.uses.val, ∀ q, x.demand = some q → (∃ z ∈ c.system.uses.val, z.demand = some q) ∨
    .Known (.External q.patterns) ∈ c.system.signatures.val ∨ ∃ y, some y ∈ d.answers.val ∧ q.patterns = y.patterns
  count : d.answers.val.length = c.answers.val.length
  most : h.patterns.val.length ≤ 4 * (P + g.bodies.val.length) + 10
  few : u.failure = none → h.patterns.val.length + (u.max_storage.val - u.storage.val) ≤ P
  brief : u.failure = none → ∀ x, some x ∈ d.answers.val → Brief h B x.patterns
  forms : u.failure = none → ∃ n, n ≤ E ∧ Tabled d.forms (Headed h N H) n
  bundles : d.bundles = c.bundles ∨ Filled d.bundles (fun _ _ => True) (1+T)

/-- **The preparation of a rewrite returns for every meter.** -/
theorem prepare_runs (conclude : Concluding) (demand : Demanding)
    (x : Poised g s f t R W D T L M N H P E B n a b ns K c m) :
    planned.signature.prepare_rewrite g s f t c m ⦃ h d u => Rendered g t R W T M N H P E B a b ns c m h d u ⦄ := by
  unfold planned.signature.prepare_rewrite
  refine WP.spec_bind (resolve_runs x.world x.titled x.good x.scale x.home x.answers x.forms x.units x.inside x.lists
    x.cap x.entries x.limit x.sealing x.start) ?_
  rintro ⟨lifted,h,c1,m1⟩ r
  simp only [uncurry_apply_pair] at r ⊢
  have world := x.world.adds r.adds
  have system : c1.system = c.system := by rw [r.frame]
  have gates : c1.gates = c.gates := by rw [r.frame]
  have plans : c1.plans = c.plans := by rw [r.frame]
  have bundles : c1.bundles = c.bundles := by rw [r.frame]
  have good : Good h c1 := ⟨system ▸ x.good.system.adds r.adds,r.stored,gates ▸ x.good.gates⟩
  have ready : Replayed h s f t R W a b c1 := by
    refine ⟨world,shelf_lists r.home.shelf,planted_adds r.adds x.planted,good,system ▸ inferring_adds r.adds x.sole,
      system ▸ filed_adds r.adds x.filed,system ▸ x.once,?_,⟨gates ▸ x.room.gates,system ▸ x.room.reads⟩,x.fit,x.space,
      system ▸ x.alone,by rw [r.count,system]; exact x.answers,?_,?_⟩
    · rw [system]
      intro i mem
      have := x.stored i mem
      rw [r.adds.program]
      exact this
    · rw [plans]
      exact fun q mem => plan_adds (x.plans q mem) r.adds
    · rw [system]
      exact fun q mem => neat_adds (x.neat q mem) r.adds
  obtain ⟨⟨d,u⟩,run,done⟩ := finishes (conclude h s f t R W a b c1 m1 ready)
  change Concluded h t R W a b c1 m1 d u at done
  have asked := demand h s f t c1 d m1 u run
  unfold sealing at run
  obtain ⟨⟨c2,m2⟩,one,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨c3,m3⟩,two,three⟩ := returned run
  simp only [uncurry_apply_pair] at three
  rw [one,bind_ok]
  simp only [uncurry_apply_pair]
  rw [two,bind_ok]
  simp only [uncurry_apply_pair]
  rw [three,bind_ok]
  simp only [uncurry_apply_pair]
  have frame : d = {c with
      system := {c.system with uses := d.system.uses, equations := d.system.equations, rows := d.system.rows}
      gates := d.gates, answers := c1.answers, plans := d.plans, forms := c1.forms, cycles := c1.cycles} := by
    have e := done.frame
    rw [r.frame] at e
    exact e
  have answers : d.answers = c1.answers := by rw [done.frame]
  have forms : d.forms = c1.forms := by rw [done.frame]
  have cycles : d.cycles = c1.cycles := by rw [done.frame]
  have same : d.bundles = c.bundles := by rw [done.frame]; exact bundles
  have clean : u.failure = none → m1.failure = none := done.later.clean
  have base : Rendered g t R W T M N H P E B a b ns c m h d u := by
    refine ⟨r.adds,r.later.trans done.later,r.home,?_,by rw [done.kept,system],plans ▸ done.older,?_,done.good,done.filed,
      done.room,done.plans,done.neat,by rw [answers]; rw [system] at asked; exact asked,
      by rw [answers]; exact r.count,r.most,?_,?_,?_,.inl same⟩
    · rw [answers,forms,cycles,same]
      exact frame
    · intro q mem
      rcases done.drawn q mem with old | ⟨e,hit,own,way⟩
      · exact .inl (plans ▸ old)
      · exact .inr ⟨e,system ▸ hit,own,by rw [answers]; exact way⟩
    · intro clear
      have := r.few (clean clear)
      have storage := done.later.storage
      rw [done.later.max_storage]
      omega
    · intro clear
      rw [answers]
      exact r.brief (clean clear)
    · intro clear
      rw [forms]
      exact r.forms (clean clear)
  cases lifted with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact returns rfl base
  | true =>
    simp only [ite_true]
    by_cases clear : u.failure = none
    · rw [ite_eq_left ((clean_iff _).mpr clear)]
      obtain ⟨_,_,tabled⟩ := base.forms clear
      have wide := x.scale.wide
      refine WP.spec_bind (arrange_runs world (furnished_adds r.adds x.furnished) x.steps ?_ r.home.shelf (by omega)
        done.good (fun q mem => (done.plans q mem).2.1) tabled.table (fun q mem e ask => ((done.neat q mem).2 e ask).2.2) u) ?_
      · intro i hit
        have := x.first i hit
        rw [r.adds.program]
        exact this
      rintro ⟨e,v⟩ ⟨frame',later,full⟩
      simp only [uncurry_apply_pair] at frame' later full ⊢
      have y : e.system = d.system := by rw [frame']
      have z : e.answers = d.answers := by rw [frame']
      have w : e.plans = d.plans := by rw [frame']
      have k : e.gates = d.gates := by rw [frame']
      have j : e.forms = d.forms := by rw [frame']
      have i : e.cycles = d.cycles := by rw [frame']
      have before : v.failure = none → u.failure = none := later.clean
      refine returns rfl ⟨base.adds,base.later.trans later,base.home,?_,by rw [y]; exact base.kept,w ▸ base.older,
        by rw [w,z]; exact base.drawn,⟨y ▸ base.good.system,z ▸ base.good.answers,k ▸ base.good.gates⟩,y ▸ base.filed,
        ⟨k ▸ base.room.gates,y ▸ base.room.reads⟩,w ▸ base.plans,y ▸ base.neat,by rw [y,z]; exact base.asked,
        z ▸ base.count,base.most,fun stop => ?_,
        fun stop => z ▸ base.brief (before stop),fun stop => j ▸ base.forms (before stop),.inr full⟩
      · rw [y,z,w,k,j,i]
        have e' := frame'
        rw [base.frame] at e'
        exact e'
      · have := base.few (before stop)
        have storage := later.storage
        rw [later.max_storage]
        omega
    · rw [ite_eq_right fun yes => clear ((clean_iff _).mp yes)]
      exact returns rfl base

end RustM4.Configured.SourceReplaying
