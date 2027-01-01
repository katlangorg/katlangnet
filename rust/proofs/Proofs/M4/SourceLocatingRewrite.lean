import Proofs.M4.SourceLocatingFinal

/-! The whole rewrite of a selected program keeps the entries of its open rows final. The
counters are those of the published pass over the selected bodies. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceSettling (Placed Grows)
open SourceScheduledSettlement (iter_runs finishes)
open SourceScheduledRewriting
open Host.Storage (cells)

section

variable {b g h k p : graph.Graph} {m u v t : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c z e d D : Nat} {w : rewrite.Rewrites}
  {s : signature.Selection} {sc : scope.Scopes} {f : «structure».Facts}
  {used : graph.Instance → Prop} {id : graph.Instance} {T K : graph.Node → Prop}

private theorem part_first {z L n a b M : Nat} (h : z + L * (n + 1) + (a + b) ≤ M) :
    z + L + a ≤ M := by
  rw [Nat.mul_succ] at h
  omega

seal nodesEach rowsEach entriesEach

private theorem bodies_final (loose : Loose Q) (q : Known b sc f) (over : Under b h)
    (reach : Reaches h sc used) (lists : Readable h) (choose : Elected h s) (base : Inside h)
    (falls : Falls h) (fit : 72057594306363392 ≤ Usize.max)
    (holders : ∀ i, used i → ∀ l, sc.levels.val[i.val]? = some l → ∀ r ∈ l.written.val,
      r.container.val < h.bodies.val.length)
    (chosen : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, K n) :
    ∀ (ids : List graph.Instance) (it : core.slice.iter.Iter graph.Instance) (g : graph.Graph)
      (m : overlay.Map) (w : rewrite.Rewrites) (mt : budget.Meter) (z e d : Nat) out, Rest it ids →
      (∀ i ∈ ids, used i ∧ i.val < h.bodies.val.length) → (ids.map (picked s)).sum = e →
      (ids.map (SourceScheduledRewriting.entered sc)).sum + ids.length = d →
      g.patterns = h.patterns →
      State Q h x y m g (i + e * nodesEach) (r + e * rowsEach + 2 * d) (c + e) → Noted g w z →
      Titled m g → z + 268435456 * ids.length + e * entriesEach ≤ Usize.max →
      Final b sc T D K m g →
      rewrite.prepared_loop it g m sc f s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted mt w = .ok out →
      Final b sc T D K out.2.1 out.1 := by
  intro ids
  induction ids with
  | nil =>
    intro it g m w mt z e d out pending _ _ _ _ p note _ _ final run
    rw [rewrite.prepared_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact final
  | cons id ids ih =>
    intro it g m w mt z e d out pending all cost turn same p note titled room final run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    obtain ⟨mine,low⟩ := all id List.mem_cons_self
    have rest : ∀ i ∈ ids, used i ∧ i.val < h.bodies.val.length :=
      fun i hit => all i (List.mem_cons_of_mem _ hit)
    obtain ⟨l,read,level⟩ := reach.level low
    have row := List.getElem?_eq_getElem (choose.rows.symm ▸ low :
      id.val < s.system.rows.val.length)
    generalize s.system.rows.val[id.val]'(choose.rows.symm ▸ low) = v at row
    simp only [List.map_cons,List.sum_cons,List.length_cons] at cost turn room
    have one : picked s id = v.val.length := by unfold picked; rw [row]
    have two : SourceScheduledRewriting.entered sc id = turns id id l.written.val := by
      unfold SourceScheduledRewriting.entered
      rw [read]
    rw [one] at cost
    rw [two] at turn
    generalize sum : (ids.map (picked s)).sum = e' at cost
    generalize count : (ids.map (SourceScheduledRewriting.entered sc)).sum = d' at turn
    subst cost
    subst turn
    simp only [Nat.add_mul] at p room
    rw [rewrite.prepared_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    rw [level,bind_ok] at run
    obtain ⟨skip,_,run⟩ := returned run
    split at run
    · exact ih next g m w mt z e' (d' + ids.length) out later
        rest sum (by rw [count]) same (p.weaken (by omega) (by omega) (by omega)) note titled
        (by omega) final run
    obtain ⟨⟨paid,mt1⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨w1,g1,m1,mt2⟩,body,run⟩ := returned run
      have p0 := p.weaken (i' := i + e' * nodesEach + v.val.length * nodesEach)
        (r' := r + e' * rowsEach + 2 * (d' + ids.length) + v.val.length * rowsEach +
          2 * (turns id id l.written.val + 1)) (c' := c + e' + v.val.length)
        (by omega) (by omega) (by omega)
      obtain ⟨_,body',note1,p1,move1⟩ := finishes (selected_runs (i := i + e' * nodesEach)
        (r := r + e' * rowsEach + 2 * (d' + ids.length)) (c := c + e') loose reach lists choose base
        mine low fit read (holders id mine l read) row same p0 note titled (part_first room) mt1)
      cases Result.ok_injective (body'.symm.trans body)
      have final1 := selected (i := i + e' * nodesEach)
        (r := r + e' * rowsEach + 2 * (d' + ids.length)) (c := c + e') loose reach lists choose base
        mine low fit read row (chosen v (List.mem_of_getElem? row)) same p0 note titled
        (part_first room) mt1 final body
      simp only [uncurry_apply_pair] at run
      dsimp only at note1 p1 move1 final1
      have same1 := move1.patterns.trans same
      obtain ⟨g2,turned,run⟩ := returned run
      obtain ⟨_,turned',p2,move2⟩ := finishes (alias_runs q over choose
        ⟨lists,same1,p1.under.stable.names⟩ base falls p1 low)
      cases Result.ok_injective (turned'.symm.trans turned)
      have final2 := final1.move (.refl K m1) (grows_of move2.under) (aliased turned)
      have move3 := move1.trans move2
      split at run
      · cases Result.ok_injective run
        exact final2
      · exact ih next g2 m1 w1 mt2
          (z + 268435456 + v.val.length * entriesEach) e' (d' + ids.length) out later rest sum
          (by rw [count]) (move2.patterns.trans same1) p2 (note1.move move2.under le_rfl)
          ⟨by rw [move3.named]; exact titled.aligned,by
            rw [move3.named]
            exact fun n hit => move3.under.written (titled.written n hit)⟩ (by omega) final2 run
    · cases Result.ok_injective run
      exact final

end

section

open SourceAdmission.SourceBranches SourceScheduledSettlement SourceScheduledResolution

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph}
  {t u : overlay.Map} {c : signature.Selection} {r : rewrite.Rewrites} {T K : graph.Node → Prop}
  {D : Nat}

/-- The entries of the open rows stay final while all selected bodies are rewritten. -/
private theorem prepared_final (wide : Usize.max ≠ 4294967295)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) (more : Extended g h)
    (choice : Elected h c) (listed : ∀ i ∈ c.system.order.val, i ∈ s.order.val)
    (e : rewrite.Rewrites) (new : rewrite.Rewrites.empty = .ok e)
    (chosen : ∀ v ∈ c.system.rows.val, ∀ n ∈ v.val, K n) (final : Final a.program s T D K t h)
    {out} (run : rewrite.prepared h t s f c n e = .ok out) :
    Final a.program s T D K out.2.1 out.1 := by
  have big := wide_max wide
  have base := ready (narrow_room wide) (fallback_room wide) state.toSettled clean
  obtain ⟨settled,x,extend,detect,_⟩ := state
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have falls : Falls a.program := (opened start).1 ▸ input_falls input
  have call := detect clean
  have blank := blank_map input start
  obtain ⟨⟨u0,g0⟩,ran,moved,named,lists⟩ := finishes (base.detects (N := Usize.max + 1) blank extend
    fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
  cases Result.ok_injective (ran.symm.trans call)
  have fallen := moved.falls base.inside falls
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,more.program⟩
  have join : Under g {g with patterns := ps} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,more.patterns⟩
  have over := moved.under.trans join
  have inside : Inside {g with patterns := ps} := ⟨more.arena.bodies,more.arena.terms,
    more.arena.rows,more.arena.operands,more.arena.chains⟩
  have readable : Readable {g with patterns := ps} := ⟨more.finite,fun v hit p mem a eq => by
    have := (more.arena.patterns v hit p mem).1
    rw [eq] at this
    exact this⟩
  have members : g.members = a.program.members := moved.under.stable.members
  have E := distinct_sum c.system.rows.val (fun v => v.val.length) choice.once
    (fun i hit => choice.rows ▸ choice.order i hit) (picked c) (by
      intro i _ v read
      unfold picked
      rw [read])
  have N := base.turns choice.once listed
  have total := choice.total
  have nodes := moved.left.nodes
  have rows := moved.left.rows
  have links := moved.left.links
  generalize sum : (c.system.order.val.map (picked c)).sum = E' at E
  generalize count : (c.system.order.val.map (SourceScheduledRewriting.entered s)).sum +
    c.system.order.val.length = N' at N
  have each : E' ≤ 536870912 := E.trans total
  have ids : c.system.order.val.length ≤ 33554432 := by omega
  have cost1 : E' * nodesEach ≤ 536870912 * nodesEach := Nat.mul_le_mul_right _ each
  have cost2 : E' * rowsEach ≤ 536870912 * rowsEach := Nat.mul_le_mul_right _ each
  have cost3 : E' * entriesEach ≤ 536870912 * entriesEach := Nat.mul_le_mul_right _ each
  have one : 536870912 * nodesEach = 864691132750102528 := by decide
  have two : 536870912 * rowsEach = 1152921508901814272 := by decide
  have three : 536870912 * entriesEach = 288230384741646336 := by decide
  rw [one] at cost1
  rw [two] at cost2
  rw [three] at cost3
  have start : State (fun _ o => ∀ n, o = .Written n → ∃ x ∈ t.places.val, x.origin = .Written n)
      {g with patterns := ps} (g.nodes.val.length + E' * nodesEach)
      (a.program.rows.val.length + 205520896 + (E' * rowsEach + 2 * N')) t {g with patterns := ps}
      (0 + E' * nodesEach) (0 + E' * rowsEach + 2 * N') (0 + E') := by
    have slots := base.edges.room.slots
    have cell : cells a.program = a.program.bodies.val.length + a.program.levels.val.length +
      a.program.nodes.val.length + 2*a.program.rows.val.length +
        2*a.program.patterns.val.length := rfl
    have stock := base.stock.1
    refine ⟨.refl _,inside,⟨moved.placed.length,fun i p read n eq =>
        ⟨p,List.mem_of_getElem? read,eq⟩,moved.placed.targets,fun p hit q eq => ?_⟩,
      ⟨?_,?_,?_,⟨?_,?_⟩,fun v hit => ?_⟩,fun j e high read => ?_⟩
    · exact members ▸ moved.placed.routes p hit q eq
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · omega
    · omega
    · have := moved.left.wide v hit
      omega
    · rw [List.getElem?_eq_none high] at read
      cases read
  unfold rewrite.prepared at run
  obtain ⟨it,begun,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs c.system.order)
  cases Result.ok_injective (again.symm.trans begun)
  exact bodies_final
    (Q := fun _ o => ∀ n, o = .Written n → ∃ x ∈ t.places.val, x.origin = .Written n)
    ⟨fun _ _ _ eq => by (cases eq),fun _ _ eq => by (cases eq),fun _ _ _ eq => by (cases eq),
      fun _ _ _ q => q⟩ base.known over (base.reaches over) readable choice inside
    (moved.falls base.inside falls) (by omega)
    (fun i hit l read r mem => over.count ▸
      (written_holders (base.written i hit l read) base.edges.members r mem)) chosen
    c.system.order.val it {g with patterns := ps} t e n 0 E' N' out pending
    (fun i hit => ⟨listed i hit,choice.order i hit⟩) sum count rfl start (blank_noted new)
    ⟨named.aligned,fun n hit => over.written (named.written n hit)⟩ (by omega) final run

/-- The rewrite of a selected program keeps the entries of its open rows final, when the
selection keeps no open expression. -/
theorem rewritten_opened (wide : Usize.max ≠ 4294967295) (elect : Elections)
    (state : Schedule.Rewrote l a s f k m g t h c n r p u z) (clean : m.failure = none)
    (own : ∀ n, T n → ∃ p, t.places.val[n.val]? = some p ∧ p.origin = .Written n)
    (tops : ∀ n z, T n → Out t n z → Top a.program s T D t h z)
    (opened : Opened a.program s T D t h)
    (apart : c.finished = true → signature.Selection.refused c 0#usize = .ok false →
      ∀ v ∈ c.system.rows.val, ∀ z ∈ v.val, ∃ p, t.places.val[z.val]? = some p ∧
        ∀ q, p.origin = .Written q → ¬ T q) : Opened a.program s T D u p := by
  have run := state.rewrote
  unfold rewrite.apply at run
  obtain ⟨e,new,run⟩ := returned run
  split at run
  · rename_i finished
    obtain ⟨b,ask,run⟩ := returned run
    cases b with
    | true =>
      cases Result.ok_injective run
      exact opened
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨⟨p',u',z',r'⟩,done,run⟩ := returned run
      cases Result.ok_injective run
      exact (prepared_final (K := fun z => ∃ v ∈ c.system.rows.val, z ∈ v.val) wide state.toMapped
        clean (elect.extended _ _ _ _ _ _ _ _ _ _ _ state.toChosen clean)
        (elect.elected _ _ _ _ _ _ _ _ _ _ _ state.toChosen finished ask)
        (elect.ordered _ _ _ _ _ _ _ _ _ _ _ state.toChosen finished ask) e new
        (fun v hit n mem => ⟨v,hit,mem⟩)
        ⟨fun z ⟨v,hit,mem⟩ => apart finished ask v hit z mem,own,tops,opened⟩ done).opened
  · cases Result.ok_injective run
    exact opened

end

end RustM4.Configured.SourceLocating
