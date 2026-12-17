import KatLangArityLaws.BindingValues
import KatLangArityLaws.SupplyCorrespondenceProduction
import KatLangArityLaws.RepeatedNameLaws
import CoreArityAlgebraProofs

open KatLang KatLang.EvaluatorCore

/-!
# The arity algebra's binder and the production binder (Q-66 item 1, December 2026)

`CoreArityAlgebra.bindArgs` binds a list of values to the names of a head. The evaluator's binder binds the
addresses of need cells, and a name's value appears only when its cell is read. Before this module only the
ALLOCATION of the two was proved equal (`algebra_binder_is_the_production_allocation`). Here the environment the
production binder RETURNS is compared, and the values its cells give when the production demand reads them.
Ledger row E-9; `BindingValues.lean` has the value embedding, the heap invariant and the read theorem.

THE DOMAIN. `Legal` heads: ordinary names, pairwise distinct, at most one of them collecting, the empty head
included; supplies of every length, accepted or rejected; every paper value (`result`, with the canonical ones
characterized by `canon_result_iff`); every entry state.

* § 2, THE ENVIRONMENT. `production_environment`: what the binder returns and leaves, for any cells and for every
  channel record, so nothing is demanded or projected. A fixed name keeps its supplied cell. The collector gets
  one fresh cell over the exact slice between (`split_positions`). `Binds.names` is the exact coverage of the
  head, `Binds.keeps` the preservation of every earlier cell. The cells may be shared.
* § 3, THE RESULT. `binding_related`: over an already formed supply whose cells hold the values (`Holds`), the
  returned environment stands for the algebra's (`Related`). `binding_result`: over a supply the call side forms
  from the values, `bindArgs ps xs = some env` if and only if production succeeds and reading the returned
  addresses gives `env`. The reads are production's own. `binding_result_states` says what they leave, and
  `readNames_related` covers every order and repetition.
* § 4, REJECTION. `binding_rejection`: the algebra's `none` is production's arity mismatch, before any binder effect.
  At an individual clause attempt the binder returns a non-match (`clause_rejection`). The dispatcher checks the
  family's count first. `rejected_counts` says which supplies the ordinary head rejects. Two
  collectors are an admission question (`two_collectors_unbound`, `two_collectors_inadmissible`).
* § 5, CALLS. `user_call_rejects` and `user_call_continues` state both at the evaluator's supplied user call.
  Whatever fails after a successful binding fails in `afterBinding`, so it is no binding failure.
  `callback_rejects` and `callback_continues` are the same for a user callback, which forms its own Ready supply.
* § 6, A REPEATED NAME is a counterexample: the algebra binds both occurrences, production compares them.

NOT COVERED, because the paper algebra has nothing for it, and not added to it: structural and literal patterns,
`meta` parameters, callable identity, failing or effectful arguments, argument views and lazy list positions, and
the general repeated-name rule (`RepeatedNameLaws.lean`, `NestedRepeatedNames.lean`). The algebra stays a model:
the evaluator is the semantics, and nothing here concerns C#.
-/

namespace KatLang.BindingResults

open CoreArityAlgebra (Val Pat Supply Env bindArgs bindPats bindFixed collect)
open KatLang.RepeatedSpread (settled settled_run production_is_settled)
open KatLang.CallbackEvaluation (counted readyCell withReady ready_allocation)

/-! ## 1. The heads -/

/-- The production head of an algebra head. -/
def head (ps : List Pat) : List NeedPattern := ps.map needPatternOfAlgebra

/-- The names a head binds, in written order. -/
def keys (ps : List Pat) : List Ident := ps.map Pat.key

/-- No pattern collects. -/
def Fixed (ps : List Pat) : Prop := ∀ p ∈ ps, p.isCollecting = false

/-- **AN ORDINARY HEAD**: its names are pairwise distinct and at most one of them collects. The empty head is
    one. -/
structure Legal (ps : List Pat) : Prop where
  distinct : (keys ps).Nodup
  single : (ps.filter Pat.isCollecting).length ≤ 1

/-- The number of names that take one argument each. -/
def fixedCount (ps : List Pat) : Nat := (ps.filter fun p => !p.isCollecting).length

theorem head_length (ps : List Pat) : (head ps).length = ps.length := by simp [head]

private theorem head_collecting (ps : List Pat) :
    ((head ps).filter NeedPattern.isCollecting).length = (ps.filter Pat.isCollecting).length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p <;> simp_all [head, List.filter_cons, needPatternOfAlgebra, NeedPattern.isCollecting, Pat.isCollecting]

private theorem count_split (ps : List Pat) :
    (ps.filter Pat.isCollecting).length + fixedCount ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p <;> simp [fixedCount, List.filter_cons, Pat.isCollecting] at ih ⊢ <;> omega

/-- **THE MINIMUM** the production binder reports and tests: one argument for each name that does not collect. -/
theorem minimum_is_fixedCount (ps : List Pat) : needMinimumSuppliedSlots (head ps) = fixedCount ps := by
  unfold needMinimumSuppliedSlots
  rw [head_length, head_collecting]
  have := count_split ps
  omega

/-- A head is all fixed names, or fixed names around one collector. -/
theorem head_cases {ps : List Pat} (h : (ps.filter Pat.isCollecting).length ≤ 1) :
    Fixed ps ∨ ∃ front x back, ps = front ++ .collecting x :: back ∧ Fixed front ∧ Fixed back := by
  induction ps with
  | nil => exact .inl fun _ h => (List.not_mem_nil h).elim
  | cons p rest ih =>
    cases p with
    | name s =>
      rcases ih (by simpa [List.filter_cons, Pat.isCollecting] using h) with hf | ⟨front, x, back, rfl, hf, hb⟩
      · refine .inl fun q hq => ?_
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact hf q hq
      · refine .inr ⟨.name s :: front, x, back, rfl, fun q hq => ?_, hb⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact hf q hq
    | collecting s =>
      refine .inr ⟨[], s, rest, rfl, fun _ h => (List.not_mem_nil h).elim, fun q hq => ?_⟩
      have hlen : (rest.filter Pat.isCollecting).length = 0 := by
        simp [List.filter_cons, Pat.isCollecting] at h ⊢
        exact h
      cases hq' : q.isCollecting with
      | false => rfl
      | true =>
        have := List.mem_filter.mpr ⟨hq, hq'⟩
        rw [List.length_eq_zero_iff.mp hlen] at this
        exact (List.not_mem_nil this).elim

private theorem head_names (ps : List Pat) : (head ps).flatMap NeedPattern.names = keys ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [head, List.map_cons, List.flatMap_cons, keys] at ih ⊢
    rw [ih]
    cases p <;> simp [needPatternOfAlgebra, NeedPattern.names, Pat.key]

private theorem filter_eq_one {name : Ident} : ∀ {names : List Ident}, names.Nodup →
    (names.filter (· == name)).length ≤ 1
  | [], _ => Nat.zero_le _
  | n :: rest, h => by
    rw [List.filter_cons]
    split
    · rename_i he
      have hne : rest.filter (· == name) = [] := by
        rw [List.filter_eq_nil_iff]
        intro m hm hm'
        exact (List.nodup_cons.mp h).1 (by rw [eq_of_beq he, ← eq_of_beq hm']; exact hm)
      simp [hne]
    · exact filter_eq_one (List.nodup_cons.mp h).2

/-- Distinct names leave the binder no repeated name to compare. -/
theorem no_repeated_names {ps : List Pat} (h : (keys ps).Nodup) : needRepeatedNames (head ps) = [] := by
  unfold needRepeatedNames
  rw [head_names]
  dsimp only
  rw [List.filter_eq_nil_iff]
  intro name _ hn
  have := filter_eq_one (name := name) h
  simp at hn
  omega

/-! ## 2. The environment the production binder returns

Both run equations hold for EVERY channel record, so for `bindingChannels`, for either mode and from every
state. So the binder of such a head asks neither channel: nothing is demanded or projected while binding. The
cells are any addresses. They may repeat, and the equations do not even need them to be valid. -/

/-- The state after the collector of a head is allocated: one fresh cell, at the old size of the heap, over the
    exact slice. Nothing else changes. -/
def withCollector (slice : List Nat) (s : EvalState) : EvalState :=
  { s with needs := s.needs.push { suspension := .collector slice } }

private theorem rebind_fresh {bound : NeedEnv} {name : Ident} (a : Nat) (h : name ∉ bound.map Prod.fst) :
    bound.rebind name a = bound ++ [(name, a)] := by
  unfold NeedEnv.rebind
  rw [List.filter_eq_self.mpr]
  intro e he
  simp only [bne_iff_ne, ne_eq]
  exact fun hn => h (List.mem_map.mpr ⟨e, he, hn⟩)

private theorem plain_fixed : ∀ (names rest : List Ident) (cells : List Nat) (sources : List (NeedSource Nat))
    (st : NeedBindState), names.length = cells.length → (st.bound.map Prod.fst ++ names).Nodup →
    plainNeedBinding (names ++ rest) (cells.map .cell ++ sources) st =
      plainNeedBinding rest sources { st with bound := st.bound ++ names.zip cells }
  | [], _, [], _, st, _, _ => by simp
  | [], _, _ :: _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, h, _ => by simp at h
  | n :: names, rest, c :: cells, sources, st, h, hnd => by
    have hfresh : n ∉ st.bound.map Prod.fst := by
      intro hm
      exact (List.nodup_append.mp hnd).2.2 n hm n List.mem_cons_self rfl
    show (needSourceAddress (.cell c) >>= fun address => _) = _
    rw [BinderCore.needSourceAddress_cell, EvalM.pure_bind]
    show plainNeedBinding (names ++ rest) (cells.map .cell ++ sources) (st.withPlain n c) = _
    rw [plain_fixed names rest cells sources _ (by simpa using h) ?_]
    · simp only [NeedBindState.withPlain, rebind_fresh c hfresh, List.zip_cons_cons, List.append_assoc,
        List.singleton_append]
    · simp only [NeedBindState.withPlain, rebind_fresh c hfresh, List.map_append, List.map_cons, List.map_nil]
      simpa [List.append_assoc] using hnd

private theorem bind_accepted (c : NeedChannels) {ps : List Pat} (hnd : (keys ps).Nodup) (cells : List Nat)
    (family : Bool) (hacc : needAcceptsCardinality (head ps) cells.length = true) :
    bindNeedPatterns c (head ps) cells family = (do
      let state ← plainNeedBinding (keys ps) (needLevelSources (head ps) cells) {}
      pure (state.map NeedBindState.bound)) := by
  rw [BinderCore.bindNeedPatterns_eq, BinderCore.bindNeedLevel_eq, BinderCore.needCardinalityGate_eq,
    no_repeated_names hnd, hacc]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [plain_patterns_bind_without_any_channel c (head ps) (keys ps) ?_ [] (by simp)]
  simp only [head, keys, List.map_map]
  congr 1
  funext p
  cases p <;> rfl

private theorem head_findIdx (ps : List Pat) :
    (head ps).findIdx? NeedPattern.isCollecting = ps.findIdx? Pat.isCollecting := by
  rw [head, List.findIdx?_map]
  congr 1
  funext p
  cases p <;> rfl

private theorem fixed_filter {ps : List Pat} (h : Fixed ps) : ps.filter Pat.isCollecting = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp [h p hp]

private theorem fixed_accepts {ps : List Pat} (h : Fixed ps) (n : Nat) :
    needAcceptsCardinality (head ps) n = decide (n = ps.length) := by
  have hany : (head ps).any NeedPattern.isCollecting = false := by
    rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨q, hq, hc⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have := h p hp
    cases p <;> simp_all [needPatternOfAlgebra, NeedPattern.isCollecting, Pat.isCollecting]
  unfold needAcceptsCardinality needMinimumSuppliedSlots
  rw [hany, head_length, head_collecting, fixed_filter h]
  by_cases hn : n = ps.length <;> simp [hn]

private theorem split_accepts {front back : List Pat} {x : Ident} (hf : Fixed front) (hb : Fixed back) (n : Nat) :
    needAcceptsCardinality (head (front ++ .collecting x :: back)) n =
      decide (front.length + back.length ≤ n) := by
  have hany : (head (front ++ .collecting x :: back)).any NeedPattern.isCollecting = true := by
    rw [List.any_eq_true]
    exact ⟨.bind x true, by simp [head, needPatternOfAlgebra], rfl⟩
  unfold needAcceptsCardinality needMinimumSuppliedSlots
  rw [hany, head_length, head_collecting, List.filter_append, fixed_filter hf,
    List.filter_cons_of_pos (by rfl), fixed_filter hb]
  simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil, Bool.true_or, Bool.and_true]
  congr 1

/-- **A HEAD WITHOUT A COLLECTOR**, over as many cells as it has names: every name is bound to ITS OWN cell, in
    written order, and the state is the one it started from. -/
theorem fixed_head_binds (c : NeedChannels) {ps : List Pat} (hfix : Fixed ps) (hnd : (keys ps).Nodup)
    (cells : List Nat) (hlen : cells.length = ps.length) (family : Bool) (s : EvalState) :
    (bindNeedPatterns c (head ps) cells family).runState s = (.ok (some ((keys ps).zip cells)), s) := by
  rw [bind_accepted c hnd cells family (by rw [fixed_accepts hfix, hlen]; simp)]
  rw [need_level_sources_without_collector (head ps) cells
    (by rw [head_findIdx, List.findIdx?_eq_none_iff]; exact hfix) (by rw [hlen, head_length])]
  have h := plain_fixed (keys ps) [] cells [] {} (by simp [keys, hlen]) (by simpa using hnd)
  rw [List.append_nil, List.append_nil] at h
  rw [h]
  simp only [plainNeedBinding, EvalM.pure_bind, List.nil_append]
  rfl

/-- **A HEAD WITH A COLLECTOR `x`**, over any number of cells from its minimum on. The names before `x` take the
    leading cells, the names after it take the trailing cells, each ITS OWN. `x` takes one fresh cell, whose slice
    is exactly the cells in between, in order; with none in between it is the empty slice. The state gains that one
    cell and nothing else. -/
theorem collecting_head_binds (c : NeedChannels) {front back : List Pat} {x : Ident} (hf : Fixed front)
    (hb : Fixed back) (hnd : (keys (front ++ .collecting x :: back)).Nodup) (leading middle trailing : List Nat)
    (hl : leading.length = front.length) (ht : trailing.length = back.length) (family : Bool) (s : EvalState) :
    (bindNeedPatterns c (head (front ++ .collecting x :: back)) (leading ++ middle ++ trailing) family).runState s =
      (.ok (some ((keys front).zip leading ++ (x, s.needs.size) :: (keys back).zip trailing)),
        withCollector middle s) := by
  rw [bind_accepted c hnd _ family (by rw [split_accepts hf hb]; simp; omega)]
  have hidx : (head (front ++ .collecting x :: back)).findIdx? NeedPattern.isCollecting = some front.length := by
    rw [head_findIdx]
    rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr hf]
    simp [List.findIdx?_cons, Pat.isCollecting]
  rw [need_level_sources_around_the_collector _ _ _ hidx (by rw [head_length]; simp; omega)]
  have h1 : (leading ++ middle ++ trailing).take front.length = leading := by
    rw [List.append_assoc, ← hl, List.take_left]
  have hsize : (leading ++ middle ++ trailing).length + 1 - (head (front ++ .collecting x :: back)).length =
      middle.length := by
    rw [head_length]; simp; omega
  have h2 : ((leading ++ middle ++ trailing).drop front.length).take middle.length = middle := by
    rw [List.append_assoc, ← hl, List.drop_left, List.take_left]
  have h3 : (leading ++ middle ++ trailing).drop (front.length + middle.length) = trailing := by
    rw [← hl, ← List.length_append, List.drop_left]
  rw [hsize, h1, h2, h3]
  have hkeys : keys (front ++ .collecting x :: back) = keys front ++ x :: keys back := by simp [keys, Pat.key]
  rw [hkeys] at hnd ⊢
  rw [plain_fixed (keys front) (x :: keys back) leading _ {} (by simp [keys, hl])
    (by simpa using (List.nodup_append.mp hnd).1)]
  have hfst : ((keys front).zip leading).map Prod.fst = keys front := by
    rw [List.map_fst_zip]; simp [keys, hl]
  have hxfresh : x ∉ ((keys front).zip leading).map Prod.fst := by
    rw [hfst]
    intro hm
    exact (List.nodup_append.mp hnd).2.2 x hm x List.mem_cons_self rfl
  show ((needSourceAddress (.collector middle) >>= fun address =>
    plainNeedBinding (keys back) (trailing.map .cell) _) >>= _).runState s = _
  rw [BinderCore.needSourceAddress_collector, EvalM.bind_assoc, EvalM.bind_runState,
    NeedControl.Allocation.allocate_run]
  dsimp only
  have h := plain_fixed (keys back) [] trailing []
    (NeedBindState.withPlain { bound := [] ++ (keys front).zip leading } x s.needs.size) (by simp [keys, ht]) (by
      simp only [NeedBindState.withPlain, List.nil_append, rebind_fresh _ hxfresh, List.map_append, hfst,
        List.map_cons, List.map_nil]
      simpa [List.append_assoc] using hnd)
  rw [List.append_nil, List.append_nil] at h
  rw [h]
  simp only [plainNeedBinding, EvalM.pure_bind, NeedBindState.withPlain, List.nil_append,
    rebind_fresh _ hxfresh, List.append_assoc, List.singleton_append]
  rfl

/-- Every supply a collecting head accepts splits that way, in exactly one way. -/
theorem supply_splits {α : Type} (front back : List Pat) (cells : List α)
    (h : front.length + back.length ≤ cells.length) :
    ∃ leading middle trailing, cells = leading ++ middle ++ trailing ∧ leading.length = front.length ∧
      trailing.length = back.length := by
  refine ⟨cells.take front.length, (cells.drop front.length).take (cells.length - front.length - back.length),
    (cells.drop front.length).drop (cells.length - front.length - back.length), ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp; omega
  · simp; omega

/-- The input positions of that split: the leading names take the first cells, the trailing names the last ones,
    and the collector everything in between. -/
theorem split_positions {α : Type} {front back : List Pat} {leading middle trailing : List α}
    (hl : leading.length = front.length) (ht : trailing.length = back.length) :
    let cells := leading ++ middle ++ trailing
    leading = cells.take front.length ∧
      middle = (cells.drop front.length).take (cells.length - front.length - back.length) ∧
      trailing = cells.drop (cells.length - back.length) := by
  intro cells
  refine ⟨?_, ?_, ?_⟩
  · show _ = (leading ++ middle ++ trailing).take _
    rw [List.append_assoc, ← hl, List.take_left]
  · show _ = ((leading ++ middle ++ trailing).drop _).take _
    have : (leading ++ middle ++ trailing).length - front.length - back.length = middle.length := by simp; omega
    rw [this, List.append_assoc, ← hl, List.drop_left, List.take_left]
  · show _ = (leading ++ middle ++ trailing).drop _
    have : (leading ++ middle ++ trailing).length - back.length = (leading ++ middle).length := by simp; omega
    rw [this, List.drop_left]

/-- **What the production binder returns and leaves for an ordinary head** over the cells `cells`, from the
    state `s`: the environment and the state of the two equations above. -/
inductive Binds (ps : List Pat) (cells : List Nat) (s : EvalState) : NeedEnv → EvalState → Prop
  | fixed (hfix : Fixed ps) (hlen : cells.length = ps.length) : Binds ps cells s ((keys ps).zip cells) s
  | collecting {front back : List Pat} {x : Ident} {leading middle trailing : List Nat}
      (hps : ps = front ++ .collecting x :: back) (hf : Fixed front) (hb : Fixed back)
      (hcells : cells = leading ++ middle ++ trailing) (hl : leading.length = front.length)
      (ht : trailing.length = back.length) :
      Binds ps cells s ((keys front).zip leading ++ (x, s.needs.size) :: (keys back).zip trailing)
        (withCollector middle s)

/-- The gate accepts exactly the supplies that some environment fits. -/
theorem accepted_binds (c : NeedChannels) {ps : List Pat} (hl : Legal ps) (cells : List Nat) (family : Bool)
    (s : EvalState) (hacc : needAcceptsCardinality (head ps) cells.length = true) :
    ∃ bound t, (bindNeedPatterns c (head ps) cells family).runState s = (.ok (some bound), t) ∧
      Binds ps cells s bound t := by
  rcases head_cases hl.single with hfix | ⟨front, x, back, rfl, hf, hb⟩
  · rw [fixed_accepts hfix, decide_eq_true_iff] at hacc
    exact ⟨_, _, fixed_head_binds c hfix hl.distinct cells hacc family s, .fixed hfix hacc⟩
  · rw [split_accepts hf hb, decide_eq_true_iff] at hacc
    obtain ⟨leading, middle, trailing, rfl, h1, h2⟩ := supply_splits front back cells hacc
    exact ⟨_, _, collecting_head_binds c hf hb hl.distinct leading middle trailing h1 h2 family s,
      .collecting rfl hf hb rfl h1 h2⟩

/-- **THE PRODUCTION ENVIRONMENT.** For an ordinary head, over any cells, the binder succeeds with `bound` in the
    state `t` exactly when they are the ones `Binds` describes. -/
theorem production_environment (c : NeedChannels) {ps : List Pat} (hl : Legal ps) (cells : List Nat)
    (family : Bool) (s : EvalState) (bound : NeedEnv) (t : EvalState) :
    (bindNeedPatterns c (head ps) cells family).runState s = (.ok (some bound), t) ↔ Binds ps cells s bound t := by
  constructor
  · intro h
    cases hacc : needAcceptsCardinality (head ps) cells.length with
    | true =>
      obtain ⟨bound', t', hrun, hb⟩ := accepted_binds c hl cells family s hacc
      cases h.symm.trans hrun
      exact hb
    | false =>
      cases family with
      | false =>
        cases h.symm.trans (call_binder_rejects_unaccepted_supply_before_any_effect c _ cells hacc s)
      | true =>
        rw [BinderCore.bindNeedPatterns_eq, family_binder_treats_unaccepted_supply_as_a_non_match c _ _ _ _ hacc] at h
        cases h
  · intro h
    cases h with
    | fixed hfix hlen => exact fixed_head_binds c hfix hl.distinct cells hlen family s
    | collecting hps hf hb hcells h1 h2 =>
      subst hps hcells
      exact collecting_head_binds c hf hb hl.distinct _ _ _ h1 h2 family s

namespace Binds

/-- **EXACT COVERAGE**: the bound names are the names of the head, each once, in written order. None is missing
    and none is added. -/
theorem names {ps : List Pat} {cells : List Nat} {s t : EvalState} {bound : NeedEnv} (h : Binds ps cells s bound t) :
    bound.map Prod.fst = keys ps := by
  cases h with
  | fixed _ hlen => rw [List.map_fst_zip]; simp [keys, hlen]
  | collecting hps _ _ _ h1 h2 =>
    subst hps
    rw [List.map_append, List.map_cons, List.map_fst_zip (by simp [keys, h1]), List.map_fst_zip (by simp [keys, h2])]
    simp [keys, Pat.key]

/-- Binding allocates the collector cell at most, and keeps every cell that was there. -/
theorem keeps {ps : List Pat} {cells : List Nat} {s t : EvalState} {bound : NeedEnv} (h : Binds ps cells s bound t)
    {b : Nat} (hb : b < s.needs.size) : t.needs[b]? = s.needs[b]? := by
  cases h with
  | fixed => rfl
  | collecting => exact NeedControl.Allocation.allocate_prefix (.collector _) s b hb

theorem other_fields {ps : List Pat} {cells : List Nat} {s t : EvalState} {bound : NeedEnv}
    (h : Binds ps cells s bound t) : t = { s with needs := t.needs } := by
  cases h <;> rfl

/-- The collector's cell is a new one: it is none of the valid cells of the supply, so no cell the caller still
    holds is replaced. -/
theorem fresh {cells : List Nat} {s : EvalState} (hvalid : ∀ a ∈ cells, a < s.needs.size) :
    s.needs.size ∉ cells := fun h => Nat.lt_irrefl _ (hvalid _ h)

end Binds

/-! ## 3. The result, read back -/

/-- The cells hold the supplied paper values, position by position. One cell may supply several positions. -/
def Holds (heap : Array NeedCell) (cells : List Nat) (xs : Supply) : Prop :=
  cells.length = xs.length ∧ ∀ p ∈ cells.zip xs, Denotes heap p.1 p.2

/-- **The production environment stands for the algebra's**: the same names in the same order, and every bound
    cell holds the value the algebra binds. -/
inductive Related (heap : Array NeedCell) : NeedEnv → Env → Prop
  | nil : Related heap [] []
  | cons {name : Ident} {a : Nat} {v : Val} {bound : NeedEnv} {env : Env} (holds : Denotes heap a v)
      (rest : Related heap bound env) : Related heap ((name, a) :: bound) ((name, v) :: env)

namespace Related

theorem names {heap : Array NeedCell} {bound : NeedEnv} {env : Env} (h : Related heap bound env) :
    bound.map Prod.fst = env.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem mono {heap heap' : Array NeedCell} {bound : NeedEnv} {env : Env} (h : Related heap bound env)
    (hm : ∀ a v, Denotes heap a v → Denotes heap' a v) : Related heap' bound env := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hm _ _ hv) ih

theorem append {heap : Array NeedCell} {b₁ b₂ : NeedEnv} {e₁ e₂ : Env} (h : Related heap b₁ e₁)
    (k : Related heap b₂ e₂) : Related heap (b₁ ++ b₂) (e₁ ++ e₂) := by
  induction h with
  | nil => exact k
  | cons hv _ ih => exact .cons hv ih

theorem zip {heap : Array NeedCell} : ∀ (names : List Ident) (cells : List Nat) (xs : Supply),
    Holds heap cells xs → Related heap (names.zip cells) (names.zip xs)
  | [], _, _, _ => .nil
  | _ :: _, [], [], _ => .nil
  | _ :: _, [], _ :: _, h => by cases h.1
  | _ :: _, _ :: _, [], h => by cases h.1
  | n :: names, a :: cells, v :: xs, h =>
    .cons (h.2 (a, v) List.mem_cons_self)
      (zip names cells xs ⟨Nat.succ.inj h.1, fun p hp => h.2 p (List.mem_cons_of_mem _ hp)⟩)

/-- A name is bound by the one exactly when it is bound by the other, and then its cell holds its value. -/
theorem lookup {heap : Array NeedCell} {bound : NeedEnv} {env : Env} (h : Related heap bound env) (name : Ident) :
    (lookupAssoc name bound = none ∧ lookupAssoc name env = none) ∨
      ∃ a v, lookupAssoc name bound = some a ∧ lookupAssoc name env = some v ∧ Denotes heap a v := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons n a v bound env hv _ ih =>
    by_cases hn : name = n
    · exact .inr ⟨a, v, by simp [lookupAssoc, hn], by simp [lookupAssoc, hn], hv⟩
    · simpa [lookupAssoc, hn] using ih

end Related

private theorem bindFixed_eq : ∀ (ps : List Pat) (xs : Supply), bindFixed ps xs = (keys ps).zip xs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: xs => by
    show (p.key, v) :: bindFixed ps xs = _
    rw [bindFixed_eq ps xs]; rfl

/-- The algebra binds exactly the supplies the production gate accepts. -/
theorem algebra_accepts {ps : List Pat} (hl : Legal ps) (xs : Supply) :
    (bindArgs ps xs).isSome = needAcceptsCardinality (head ps) xs.length := by
  rw [CoreArityAlgebra.bindArgs_eq_bindPats, algebra_binder_is_the_production_allocation]
  show _ = needAcceptsCardinality (ps.map needPatternOfAlgebra) xs.length
  cases h : needAcceptsCardinality (ps.map needPatternOfAlgebra) xs.length <;> simp [hl.single]

private theorem Holds.split {heap : Array NeedCell} {leading middle trailing : List Nat} {xs : Supply}
    (h : Holds heap (leading ++ middle ++ trailing) xs) :
    ∃ l m t, xs = l ++ m ++ t ∧ Holds heap leading l ∧ Holds heap middle m ∧ Holds heap trailing t := by
  have split2 : ∀ {a b : List Nat} {xs : Supply}, Holds heap (a ++ b) xs →
      ∃ l m, xs = l ++ m ∧ Holds heap a l ∧ Holds heap b m := by
    intro a b xs h
    have hlen : a.length + b.length = xs.length := by simpa using h.1
    refine ⟨xs.take a.length, xs.drop a.length, (List.take_append_drop _ _).symm, ⟨by simp; omega, ?_⟩,
      ⟨by simp; omega, ?_⟩⟩ <;> intro p hp <;> apply h.2 p
    · rw [← List.take_append_drop a.length xs, List.zip_append (by simp; omega)]
      exact List.mem_append_left _ (by simpa using hp)
    · rw [← List.take_append_drop a.length xs, List.zip_append (by simp; omega)]
      exact List.mem_append_right _ (by simpa using hp)
  obtain ⟨lm, t, rfl, hlm, ht⟩ := split2 h
  obtain ⟨l, m, rfl, hl, hm⟩ := split2 hlm
  exact ⟨l, m, t, rfl, hl, hm, ht⟩

/-- A fresh collector over cells that hold `xs` holds the paper's collected list. -/
theorem collector_denotes {s : EvalState} {cells : List Nat} {xs : Supply} (h : Holds s.needs cells xs) :
    Denotes (withCollector cells s).needs s.needs.size (collect xs) := by
  have hfst : (cells.zip xs).map Prod.fst = cells := List.map_fst_zip (Nat.le_of_eq h.1)
  have hsnd : (cells.zip xs).map Prod.snd = xs := List.map_snd_zip (Nat.le_of_eq h.1.symm)
  have key := Denotes.collector (heap := (withCollector cells s).needs) (a := s.needs.size) (cells.zip xs)
    (cell := { suspension := .collector cells }) (by simp [withCollector]) (by rw [hfst]) (.inl rfl)
    (fun p hp => (h.2 p hp).valid) (fun p hp => (h.2 p hp).push #[_])
  rwa [hsnd] at key

/-- **THE BINDING RESULT, over an already formed supply** of cells that hold the values: whatever the algebra
    binds, the production binder returns an environment that stands for it. The cells may be shared, read or
    unread, and Ready cells or collectors. -/
theorem binding_related (c : NeedChannels) {ps : List Pat} (hl : Legal ps) {cells : List Nat} {xs : Supply}
    {s : EvalState} (hx : Holds s.needs cells xs) (family : Bool) {env : Env} (henv : bindArgs ps xs = some env) :
    ∃ bound t, (bindNeedPatterns c (head ps) cells family).runState s = (.ok (some bound), t) ∧
      Binds ps cells s bound t ∧ Related t.needs bound env := by
  have hacc : needAcceptsCardinality (head ps) cells.length = true := by
    rw [hx.1, ← algebra_accepts hl, henv]; rfl
  obtain ⟨bound, t, hrun, hb⟩ := accepted_binds c hl cells family s hacc
  refine ⟨bound, t, hrun, hb, ?_⟩
  cases hb with
  | fixed hfix hlen =>
    have : bindArgs ps xs = some (bindFixed ps xs) := by
      rw [CoreArityAlgebra.bindArgs_eq_bindPats]
      unfold bindPats
      rw [fixed_filter hfix]
      exact ite_eq_left (hlen.symm.trans hx.1)
    cases henv.symm.trans this
    rw [bindFixed_eq]
    exact .zip _ _ _ hx
  | @collecting front back x leading middle trailing hps hf hb hcells h1 h2 =>
    subst hps hcells
    obtain ⟨l, m, r, rfl, hl', hm, hr⟩ := hx.split
    have := CoreArityAlgebra.bindPats_collect_exact front back x l m r hf hb (hl'.1.symm.trans h1)
      (hr.1.symm.trans h2)
    cases henv.symm.trans this
    rw [bindFixed_eq, bindFixed_eq]
    have lift : ∀ a v, Denotes s.needs a v → Denotes (withCollector middle s).needs a v :=
      fun a v h => h.push #[_]
    exact ((Related.zip _ _ _ hl').mono lift).append
      (.cons (collector_denotes hm) ((Related.zip _ _ _ hr).mono lift))

/-- Read every bound name once, in order, through the production demand. -/
def readAll (bound : NeedEnv) : EvalM (List (Ident × CountedResult)) :=
  bound.mapM fun entry => do pure (entry.1, ← demandNeedRecursive entry.2)

/-- Read the names asked for, in that order and as often as they are asked for. A name's cell is found as the
    evaluator's parameter read finds it (`lookupAssoc`, `EvaluatorInstallation.param_arm`). -/
def readNames (bound : NeedEnv) (names : List Ident) : EvalM (List CountedResult) :=
  names.mapM fun name =>
    match lookupAssoc name bound with
    | some a => demandNeedRecursive a
    | none => throw (Error.unknownName name)

/-- What the algebra's environment says those reads give. -/
def values (env : Env) : List (Ident × CountedResult) := env.map fun entry => (entry.1, value entry.2)

theorem values_injective : ∀ {e₁ e₂ : Env}, values e₁ = values e₂ → e₁ = e₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (n, v) :: e₁, (m, w) :: e₂, h => by
    have h' := List.cons.inj h
    have hp := Prod.mk.inj h'.1
    obtain ⟨hn, hv⟩ := hp
    dsimp only at hn hv
    rw [hn, value_injective hv, values_injective h'.2]

open _root_.KatLang.NeedControl.Schedule (schedule mapM_schedule)

private theorem schedule_via {α β : Type} {f : α → EvalM β} {cell : α → Nat × Val} {g : α → β} :
    ∀ (xs : List α) (s t : EvalState),
    (∀ x ∈ xs, ∀ s t, (demandNeedRecursive (cell x).1).runState s = (.ok (value (cell x).2), t) →
      (f x).runState s = (.ok (g x), t)) →
    schedule demandNeedRecursive ((xs.map cell).map Prod.fst) s =
      (.ok ((xs.map cell).map fun p => value p.2), t) →
    schedule f xs s = (.ok (xs.map g), t)
  | [], s, t, _, h => by cases h; rfl
  | x :: xs, s, t, hf, h => by
    simp only [List.map_cons, schedule] at h ⊢
    rcases hr : (demandNeedRecursive (cell x).1).runState s with ⟨_ | v | _, u⟩ <;> rw [hr] at h <;>
      dsimp only at h
    · cases h
    · rcases hk : schedule demandNeedRecursive ((xs.map cell).map Prod.fst) u with ⟨_ | vs | _, w⟩ <;>
        rw [hk] at h <;> dsimp only at h
      · cases h
      · cases h
        rw [hf x List.mem_cons_self s u hr]
        dsimp only
        rw [schedule_via xs u _ (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hk]
      · cases h
    · cases h

/-- Reading a list of entries, each with the cell it reads and the value that cell holds. -/
private theorem mapM_reads {α β : Type} {f : α → EvalM β} {cell : α → Nat × Val} {g : α → β} (xs : List α)
    (s : EvalState) (hf : ∀ x ∈ xs, ∀ s t, (demandNeedRecursive (cell x).1).runState s =
      (.ok (value (cell x).2), t) → (f x).runState s = (.ok (g x), t))
    (hd : ∀ x ∈ xs, Denotes s.needs (cell x).1 (cell x).2) :
    ∃ t, (xs.mapM f).runState s = (.ok (xs.map g), t) ∧ Reads s t ∧
      (∀ x ∈ xs, Done t.needs (cell x).1 (cell x).2) ∧
      (∀ b : Nat, (∀ x ∈ xs, ¬ Reaches s.needs (cell x).1 b) → t.needs[b]? = s.needs[b]?) ∧
      ∀ n, Settled n s.needs → Settled n t.needs := by
  have hmem : ∀ {P : Nat × Val → Prop}, (∀ x ∈ xs, P (cell x)) → ∀ p ∈ xs.map cell, P p := by
    intro P h p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact h x hx
  obtain ⟨t, hrun, hreads, hdone, hun, hset⟩ := schedule_reads (demand := demandNeedRecursive) (xs.map cell) s
    (fun p _ u hu => demand_denotes p.1 p.2 u hu) (hmem (P := fun p => Denotes s.needs p.1 p.2) hd)
  refine ⟨t, ?_, hreads, fun x hx => hdone _ (List.mem_map_of_mem hx), fun b hb => hun b ?_, hset⟩
  · rw [mapM_schedule]; exact schedule_via xs s t hf hrun
  · exact hmem (P := fun p => ¬ Reaches s.needs p.1 b) hb

/-- Reading completed cells again changes nothing. -/
private theorem mapM_again {α β : Type} {f : α → EvalM β} {cell : α → Nat × Val} {g : α → β} (s : EvalState) :
    ∀ xs : List α, (∀ x ∈ xs, ∀ s t, (demandNeedRecursive (cell x).1).runState s =
      (.ok (value (cell x).2), t) → (f x).runState s = (.ok (g x), t)) →
    (∀ x ∈ xs, Done s.needs (cell x).1 (cell x).2) → (xs.mapM f).runState s = (.ok (xs.map g), s) := by
  intro xs hf hd
  rw [mapM_schedule]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [schedule, hf x List.mem_cons_self s s (demand_again (hd x List.mem_cons_self)),
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (fun y hy => hd y (List.mem_cons_of_mem _ hy)),
      List.map_cons]

/-- The two environments, entry by entry. -/
private theorem Related.entries {heap : Array NeedCell} {bound : NeedEnv} {env : Env} (h : Related heap bound env) :
    ∃ es : List (Ident × Nat × Val), bound = es.map (fun e => (e.1, e.2.1)) ∧
      env = es.map (fun e => (e.1, e.2.2)) ∧ ∀ e ∈ es, Denotes heap e.2.1 e.2.2 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | @cons n a v bound env hv _ ih =>
    obtain ⟨es, rfl, rfl, hes⟩ := ih
    refine ⟨(n, a, v) :: es, rfl, rfl, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hv
    · exact hes e he

private theorem mapM_map {α β γ : Type} (h : α → β) (f : β → EvalM γ) (xs : List α) :
    (xs.map h).mapM f = xs.mapM (f ∘ h) := by
  apply EvalM.ext; intro s
  rw [mapM_schedule, mapM_schedule]
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, schedule, Function.comp_apply]
    rcases (f (h x)).runState s with ⟨_ | v | _, u⟩ <;> dsimp only
    rw [ih u]

/-- **READING THE WHOLE ENVIRONMENT** gives the algebra's, name by name: every value with its exact boundary and
    count. It completes cells and does nothing else; afterwards every bound cell is completed, and a second
    reading gives the same and leaves the state exactly as it is. -/
theorem readAll_related {s : EvalState} {bound : NeedEnv} {env : Env} (h : Related s.needs bound env) :
    ∃ t, (readAll bound).runState s = (.ok (values env), t) ∧ Reads s t ∧
      (∀ entry ∈ bound, ∃ v, Done t.needs entry.2 v) ∧ (∀ n, Settled n s.needs → Settled n t.needs) ∧
      (∀ b : Nat, (∀ entry ∈ bound, ¬ Reaches s.needs entry.2 b) → t.needs[b]? = s.needs[b]?) ∧
      (readAll bound).runState t = (.ok (values env), t) := by
  obtain ⟨es, rfl, rfl, hes⟩ := h.entries
  have hf : ∀ e ∈ es, ∀ s t, (demandNeedRecursive e.2.1).runState s = (.ok (value e.2.2), t) →
      (((fun entry : Ident × Nat => do pure (entry.1, ← demandNeedRecursive entry.2)) ∘
        fun e : Ident × Nat × Val => (e.1, e.2.1)) e : EvalM (Ident × CountedResult)).runState s =
        (.ok (e.1, value e.2.2), t) := by
    intro e _ s t h
    show (demandNeedRecursive e.2.1 >>= fun v => pure (e.1, v)).runState s = _
    rw [EvalM.bind_runState, h]; rfl
  unfold readAll values
  rw [mapM_map, List.map_map]
  obtain ⟨t, hrun, hreads, hdone, hun, hset⟩ := mapM_reads (cell := fun e => (e.2.1, e.2.2)) es s hf hes
  refine ⟨t, hrun, hreads, ?_, hset, fun b hb => hun b fun e he => hb _ (List.mem_map_of_mem he),
    mapM_again t es hf hdone⟩
  intro entry hentry
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hentry
  exact ⟨_, hdone e he⟩

/-- **READING BY NAME, IN ANY ORDER AND AS OFTEN AS WANTED**: each read gives the value the algebra binds to that
    name. `picked` lists the names with those values. -/
theorem readNames_related {s : EvalState} {bound : NeedEnv} {env : Env} (h : Related s.needs bound env)
    (picked : List (Ident × Val)) (hp : ∀ p ∈ picked, lookupAssoc p.1 env = some p.2) :
    ∃ t, (readNames bound (picked.map Prod.fst)).runState s = (.ok (picked.map fun p => value p.2), t) ∧
      Reads s t := by
  have hl : ∀ p ∈ picked, lookupAssoc p.1 bound = some ((lookupAssoc p.1 bound).getD 0) ∧
      Denotes s.needs ((lookupAssoc p.1 bound).getD 0) p.2 := by
    intro p hpm
    rcases h.lookup p.1 with ⟨_, hn⟩ | ⟨a, v, ha, hv, hd⟩
    · cases hn.symm.trans (hp p hpm)
    · cases hv.symm.trans (hp p hpm)
      rw [ha]; exact ⟨rfl, hd⟩
  unfold readNames
  rw [mapM_map]
  obtain ⟨t, hrun, hreads, _⟩ := mapM_reads (g := fun p : Ident × Val => value p.2)
    (cell := fun p : Ident × Val => ((lookupAssoc p.1 bound).getD 0, p.2)) picked s (f := _) (by
      intro p hpm s t h
      show (match lookupAssoc p.1 bound with
        | some a => demandNeedRecursive a
        | none => throw (Error.unknownName p.1)).runState s = _
      rw [(hl p hpm).1]
      exact h) (fun p hpm => (hl p hpm).2)
  exact ⟨t, hrun, hreads⟩

/-! ### The production instance: a supply formed from the values -/

/-- Form one Ready cell per value and bind the head over them, as a call over a formed supply does. -/
def bindReady (ps : List Pat) (xs : Supply) : EvalM (Option NeedEnv) := do
  bindNeedPatterns bindingChannels (head ps) (← (xs.map value).mapM readyNeed)

/-- The addresses that supply gets: the next ones of the heap, in order. -/
def readyCells (xs : Supply) (s : EvalState) : List Nat := List.range' s.needs.size xs.length

/-- **The heap invariant is discharged**: from every state, the cells of a supply formed from values hold them. -/
theorem ready_holds (xs : Supply) (s : EvalState) :
    Holds (withReady (xs.map value) s).needs (readyCells xs s) xs := by
  refine ⟨by simp [readyCells], fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  rw [List.getElem?_zip_eq_some] at hi
  obtain ⟨ha, hv⟩ := hi
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp hv).1
  have : p.1 = s.needs.size + i := by
    rw [readyCells, List.getElem?_range' hlt] at ha
    have := Option.some.inj ha
    omega
  rw [this]
  exact ready_denotes xs s hv

theorem bindReady_run (ps : List Pat) (xs : Supply) (s : EvalState) :
    (bindReady ps xs).runState s =
      (bindNeedPatterns bindingChannels (head ps) (readyCells xs s)).runState (withReady (xs.map value) s) := by
  unfold bindReady
  rw [EvalM.bind_runState, ready_allocation]
  simp [readyCells]

private theorem ready_keeps (xs : Supply) (s : EvalState) {b : Nat} (hb : b < s.needs.size) :
    (withReady (xs.map value) s).needs[b]? = s.needs[b]? := by
  simp [withReady, Array.getElem?_append_left hb]

private theorem ready_unread (xs : Supply) (s : EvalState) {b : Nat} {cell : NeedCell} (hb : s.needs.size ≤ b)
    (h : (withReady (xs.map value) s).needs[b]? = some cell) : cell.state = .suspended := by
  rw [withReady, Array.getElem?_append_right hb] at h
  simp only [List.getElem?_toArray, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨v, _, rfl⟩ := h
  rfl

/-- After every bound name is read, every SUPPLIED cell is completed: a fixed name's own cell, and through the
    collector each of the cells it collected. -/
theorem supplied_cells_done {ps : List Pat} {cells : List Nat} {s t u : EvalState} {bound : NeedEnv} {n : Nat}
    (h : Binds ps cells s bound t) (hreads : Reads t u) (hdone : ∀ entry ∈ bound, ∃ v, Done u.needs entry.2 v)
    (hset : Settled n u.needs) (hn : n ≤ s.needs.size) : ∀ a ∈ cells, ∃ v, Done u.needs a v := by
  have inzip : ∀ {names : List Ident} {cells : List Nat}, names.length = cells.length → ∀ a ∈ cells,
      ∃ name, (name, a) ∈ names.zip cells := by
    intro names cells hlen a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨names[i], List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_eq_getElem (by omega), hi⟩⟩⟩
  intro a ha
  cases h with
  | fixed _ hlen =>
    obtain ⟨name, hm⟩ := inzip (names := keys ps) (by simp [keys, hlen]) a ha
    exact hdone _ hm
  | @collecting front back x leading middle trailing hps _ _ hcells h1 h2 =>
    subst hcells
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨name, hm⟩ := inzip (names := keys front) (by simp [keys, h1]) a ha
        exact hdone _ (List.mem_append_left _ hm)
      · obtain ⟨v, cell, hc, hs⟩ := hdone (x, s.needs.size) (List.mem_append_right _ List.mem_cons_self)
        refine hset s.needs.size cell middle _ hn hc hs ?_ a ha
        have := hreads.2.suspension s.needs.size
        rw [hc] at this
        simpa [withCollector] using this
    · obtain ⟨name, hm⟩ := inzip (names := keys back) (by simp [keys, h2]) a ha
      exact hdone _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))

private theorem reaches_from {n : Nat} {heap : Array NeedCell} (h : ∀ (c : Nat) (cell : NeedCell) (slice : List Nat),
    n ≤ c → heap[c]? = some cell → cell.suspension = .collector slice → ∀ b ∈ slice, n ≤ b) {a b : Nat}
    (hr : Reaches heap a b) (ha : n ≤ a) : n ≤ b := by
  induction hr with
  | self => exact ha
  | item hc hs hb _ ih => exact ih (h _ _ _ ha hc hs _ hb)

/-- **THE BINDING RESULT, with every state.** Let the algebra bind `env`. From any state, the production call side
    forms the supply and binds it in the state `t`, and reading the returned environment gives `env` in the state
    `u`. The environment is the one of § 2 and stands for `env`. Reading completes cells and does nothing else;
    afterwards every supplied cell is completed, and reading again changes nothing. All cells that were there
    before the call are the same cells. -/
theorem binding_result_states {ps : List Pat} (hl : Legal ps) {xs : Supply} {env : Env}
    (henv : bindArgs ps xs = some env) (s : EvalState) :
    ∃ bound t u, (bindReady ps xs).runState s = (.ok (some bound), t) ∧
      (readAll bound).runState t = (.ok (values env), u) ∧
      Binds ps (readyCells xs s) (withReady (xs.map value) s) bound t ∧ Related t.needs bound env ∧ Reads t u ∧
      (∀ a ∈ readyCells xs s, ∃ v, Done u.needs a v) ∧ (readAll bound).runState u = (.ok (values env), u) ∧
      ∀ b < s.needs.size, u.needs[b]? = s.needs[b]? := by
  obtain ⟨bound, t, hrun, hb, hrel⟩ := binding_related bindingChannels hl (ready_holds xs s) false henv
  obtain ⟨u, hread, hreads, hdone, hset, hun, hagain⟩ := readAll_related hrel
  have hsize : s.needs.size ≤ (withReady (xs.map value) s).needs.size := by simp [withReady]
  have hunread : ∀ (b : Nat) (cell : NeedCell), s.needs.size ≤ b → t.needs[b]? = some cell →
      cell.state = .suspended := by
    intro b cell hsb hc
    cases hb with
    | fixed => exact ready_unread xs s hsb hc
    | collecting =>
      simp only [withCollector, Array.getElem?_push] at hc
      split at hc
      · cases hc; rfl
      · exact ready_unread xs s hsb hc
  refine ⟨bound, t, u, by rw [bindReady_run]; exact hrun, hread, hb, hrel, hreads,
    supplied_cells_done hb hreads hdone (hset _ (settled_of_unread hunread)) hsize, hagain, fun b hlt => ?_⟩
  have hcells : ∀ a ∈ readyCells xs s, s.needs.size ≤ a := fun a ha => (List.mem_range'_1.mp ha).1
  rw [hun b, hb.keeps (Nat.lt_of_lt_of_le hlt hsize), ready_keeps xs s hlt]
  intro entry hentry hr
  refine Nat.lt_irrefl b (Nat.lt_of_lt_of_le hlt (reaches_from ?_ hr ?_))
  · intro c cell slice hc hcell hslice b hbs
    have old : (withReady (xs.map value) s).needs[c]? = some cell → False := by
      intro h
      rw [withReady, Array.getElem?_append_right hc] at h
      simp only [List.getElem?_toArray, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨v, _, rfl⟩ := h
      cases hslice
    cases hb with
    | fixed => exact (old hcell).elim
    | collecting _ _ _ hsplit _ _ =>
      simp only [withCollector, Array.getElem?_push] at hcell
      split at hcell
      · cases hcell
        cases hslice
        exact hcells b (by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_right _ hbs))
      · exact (old hcell).elim
  · cases hb with
    | fixed => exact hcells _ (List.of_mem_zip hentry).2
    | collecting _ _ _ hsplit _ _ =>
      rcases List.mem_append.mp hentry with h | h
      · exact hcells _ (by rw [hsplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip h).2))
      · rcases List.mem_cons.mp h with rfl | h
        · exact hsize
        · exact hcells _ (by rw [hsplit]; exact List.mem_append_right _ (List.of_mem_zip h).2)

/-- **THE BINDING RESULT: `bindArgs` AND THE PRODUCTION BINDER AGREE, in both directions.** For an ordinary head
    and any supply of paper values, from every state: the algebra binds exactly `env` if and only if the
    production call side forms the supply, binds it, and reading the returned environment through the production
    demand gives exactly the names and values of `env`, in order. -/
theorem binding_result {ps : List Pat} (hl : Legal ps) (xs : Supply) (env : Env) (s : EvalState) :
    bindArgs ps xs = some env ↔ ∃ bound t u, (bindReady ps xs).runState s = (.ok (some bound), t) ∧
      (readAll bound).runState t = (.ok (values env), u) := by
  constructor
  · intro h
    obtain ⟨bound, t, u, h1, h2, _⟩ := binding_result_states hl h s
    exact ⟨bound, t, u, h1, h2⟩
  · rintro ⟨bound, t, u, h1, h2⟩
    cases henv : bindArgs ps xs with
    | some env' =>
      obtain ⟨bound', t', u', h1', h2', _⟩ := binding_result_states hl henv s
      cases h1.symm.trans h1'
      have h := h2'.symm.trans h2
      simp only [Prod.mk.injEq, EvalOutcome.ok.injEq] at h
      rw [values_injective h.1]
    | none =>
      have hacc : needAcceptsCardinality (head ps) (readyCells xs s).length = false := by
        have := algebra_accepts hl xs
        rw [henv] at this
        simpa [readyCells] using this.symm
      rw [bindReady_run, call_binder_rejects_unaccepted_supply_before_any_effect _ _ _ hacc] at h1
      cases h1

/-! ## 4. Rejection -/

/-- **REJECTION.** For an ordinary head, over any cells: the algebra binds nothing if and only if the production
    binder fails with the arity mismatch of the minimum and the supplied count, in the state it started from. So
    nothing is demanded, projected or allocated first. It holds for every channel record, whatever the cells
    hold. -/
theorem binding_rejection (c : NeedChannels) {ps : List Pat} (hl : Legal ps) (cells : List Nat) (xs : Supply)
    (hlen : cells.length = xs.length) (s : EvalState) :
    bindArgs ps xs = none ↔ (bindNeedPatterns c (head ps) cells).runState s =
      (.error (.arityMismatch (fixedCount ps) xs.length), s) := by
  have h := algebra_accepts hl xs
  rw [← hlen] at h
  cases hacc : needAcceptsCardinality (head ps) cells.length with
  | false =>
    rw [hacc] at h
    rw [call_binder_rejects_unaccepted_supply_before_any_effect c _ _ hacc, minimum_is_fixedCount, hlen]
    simpa using h
  | true =>
    rw [hacc] at h
    obtain ⟨bound, t, hrun, _⟩ := accepted_binds c hl cells false s hacc
    rw [hrun]
    refine ⟨fun hn => ?_, fun hn => by cases hn⟩
    rw [hn] at h
    cases h

/-- The binder in clause mode returns a non-match on a rejected count. This is the individual attempt's
    convention. Family dispatch checks the count before trying any clause and reports an arity mismatch if
    no head accepts it (`FamilyDispatch.select_count_before_attempts`). Family heads cannot collect directly
    among their call arguments (Q-47). -/
theorem clause_rejection (c : NeedChannels) {ps : List Pat} (hl : Legal ps) (cells : List Nat) (xs : Supply)
    (hlen : cells.length = xs.length) (s : EvalState) :
    bindArgs ps xs = none ↔ (bindNeedPatterns c (head ps) cells true).runState s = (.ok none, s) := by
  have h := algebra_accepts hl xs
  rw [← hlen] at h
  cases hacc : needAcceptsCardinality (head ps) cells.length with
  | false =>
    rw [hacc] at h
    rw [BinderCore.bindNeedPatterns_eq, family_binder_treats_unaccepted_supply_as_a_non_match c _ _ _ _ hacc]
    refine ⟨fun _ => rfl, fun _ => by simpa using h⟩
  | true =>
    rw [hacc] at h
    obtain ⟨bound, t, hrun, _⟩ := accepted_binds c hl cells true s hacc
    rw [hrun]
    refine ⟨fun hn => ?_, fun hn => by cases hn⟩
    rw [hn] at h
    cases h

/-- Which supplies those are: too few for the names that take one each, or, without a collector, too many. -/
theorem rejected_counts {ps : List Pat} (hl : Legal ps) (xs : Supply) :
    bindArgs ps xs = none ↔ xs.length < fixedCount ps ∨ (Fixed ps ∧ fixedCount ps < xs.length) := by
  have h := algebra_accepts hl xs
  have hn : bindArgs ps xs = none ↔ needAcceptsCardinality (head ps) xs.length = false := by
    rw [← h]; cases bindArgs ps xs <;> simp
  have hcount := count_split ps
  rw [hn]
  rcases head_cases hl.single with hfix | ⟨front, x, back, rfl, hf, hb⟩
  · rw [fixed_filter hfix] at hcount
    simp only [List.length_nil] at hcount
    rw [fixed_accepts hfix, decide_eq_false_iff_not]
    refine ⟨fun h => ?_, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
    by_cases hlt : xs.length < fixedCount ps
    · exact .inl hlt
    · exact .inr ⟨hfix, by omega⟩
  · have hone : (front ++ Pat.collecting x :: back).filter Pat.isCollecting = [.collecting x] := by
      rw [List.filter_append, fixed_filter hf, List.filter_cons_of_pos (by rfl), fixed_filter hb]; rfl
    rw [hone] at hcount
    simp only [List.length_append, List.length_cons, List.length_nil] at hcount
    rw [split_accepts hf hb, decide_eq_false_iff_not]
    refine ⟨fun h => .inl (by omega), fun h => ?_⟩
    rcases h with h | ⟨h, _⟩
    · omega
    · cases h (.collecting x) (by simp)

/-! ### Two collectors are not the runtime binder's question

With two collectors the algebra binds nothing (`two_collectors_unbound`). The production cardinality gate can
accept such a head and the allocation can then be wrong (`two_collectors_misallocate`). No admitted call reaches it, because
admission refuses the signature before evaluation (`two_collectors_inadmissible`). So the correspondence above
is stated for at most one. -/

theorem two_collectors_unbound {ps : List Pat} (h : 2 ≤ (ps.filter Pat.isCollecting).length) (xs : Supply) :
    bindArgs ps xs = none := by
  rw [CoreArityAlgebra.bindArgs_eq_bindPats, algebra_binder_is_the_production_allocation,
    ite_eq_right (fun hk => by omega)]

/-- The written parameter list of an algebra head. -/
def signature (ps : List Pat) : List ParameterPattern :=
  ps.map fun
    | .name s => .capture { name := s }
    | .collecting s => .capture { name := s, kind := .collecting }

/-- The head the evaluator binds a call through is the production head of § 1. -/
theorem signature_head (ps : List Pat) : (signature ps).map NeedPattern.ofParameter = head ps := by
  unfold signature head
  rw [List.map_map]
  congr 1
  funext p
  cases p <;> simp [NeedPattern.ofParameter, needPatternOfAlgebra]

private theorem signature_count (ps : List Pat) :
    ParameterPattern.collectingCaptureCountAtCurrentLevel (signature ps) = (ps.filter Pat.isCollecting).length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    unfold signature at ih ⊢
    cases p <;> simp [ParameterPattern.collectingCaptureCountAtCurrentLevel, List.filter_cons, Pat.isCollecting, ih,
      Nat.add_comm]

private theorem signature_flat (ps : List Pat) :
    ParameterPattern.anyHasSingletonSequenceGroup (signature ps) = false ∧
      ParameterPattern.anyHasMultipleCollectingLevel (signature ps) = false := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    unfold signature at ih ⊢
    cases p <;> simp [ParameterPattern.anyHasSingletonSequenceGroup, ParameterPattern.hasSingletonSequenceGroup,
      ParameterPattern.anyHasMultipleCollectingLevel, ParameterPattern.hasMultipleCollectingLevel, ih.1, ih.2]

private theorem signature_occurrences (name : Ident) (ps : List Pat) :
    ParameterPattern.anyNameOccurrences name (signature ps) = ((keys ps).filter (· == name)).length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    unfold signature keys at ih ⊢
    cases p <;> simp only [List.map_cons, ParameterPattern.anyNameOccurrences, ParameterPattern.nameOccurrences,
      List.filter_cons, Pat.key, ih] <;> split <;> simp <;> omega

/-- **The signature rule (X-02) accepts every ordinary head**, so a program can hold it. -/
theorem legal_signature_is_valid {ps : List Pat} (hl : Legal ps) :
    ParameterPattern.signatureViolation? (signature ps) = none := by
  have hrep : ParameterPattern.hasRepeatedCaptureNameIncludingCollecting (signature ps) = false := by
    unfold ParameterPattern.hasRepeatedCaptureNameIncludingCollecting
    rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨name, _, hn⟩
    rw [signature_occurrences, decide_eq_true_iff] at hn
    have := filter_eq_one (name := name) hl.distinct
    omega
  have hmany : ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel (signature ps) = false := by
    unfold ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel
    have := hl.single
    rw [signature_count, (signature_flat ps).2]
    simp; omega
  unfold ParameterPattern.signatureViolation?
  rw [(signature_flat ps).1, hmany, hrep]; rfl

/-- ... and refuses every head with two collectors. -/
theorem two_collectors_inadmissible {ps : List Pat} (h : 2 ≤ (ps.filter Pat.isCollecting).length) :
    ParameterPattern.signatureViolation? (signature ps) = some .multipleCollectingAtOneLevel := by
  have hmany : ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel (signature ps) = true := by
    unfold ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel
    rw [signature_count]
    simp; omega
  unfold ParameterPattern.signatureViolation?
  rw [(signature_flat ps).1, hmany]; rfl

/-! ## 5. The connection to a call -/

/-- The unpacking of an argument view (issue #207) never applies to such a head: it looks only at a head that is
    one unpacking receiver, and these patterns are plain names. -/
theorem head_not_unpacked (ps : List Pat) (cells : List Nat) : unpackingHead? (head ps) cells = none := by
  cases h : unpackingHead? (head ps) cells with
  | none => rfl
  | some r =>
    obtain ⟨targets, cell⟩ := r
    have hp := ((unpackingHead?_eq_some_iff _ _ _ _).mp h).1
    rcases ps with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · cases hp
    · cases p <;> simp [head, needPatternOfAlgebra] at hp
    · simp [head] at hp

/-- So the head binder of a user call and of a user loop step IS the binder of § 2 at the production channels. -/
theorem user_head_is_the_binder (ps : List Pat) (cells : List Nat) :
    bindUserHead (head ps) cells = bindNeedPatterns bindingChannels (head ps) cells := by
  rw [bindUserHead_is_core, EvalBody.bindUserHead_ordinary _ _ _ (head_not_unpacked ps cells),
    bindingChannels_is_core]

/-- What a user call runs AFTER its binder has returned `bound`: the output check, the callee's context, and the
    body at the call's value boundary. Every failure in here comes after a successful binding. -/
def afterBinding (callee : Algorithm) (bound : NeedEnv) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult := do
  let result ← ((do
    if (Algorithm.output callee).isEmpty then throw (Error.missingOutput .own)
    let next ← needBindingContext ctx bound
    if let some address ← valueViewCell? callee ctx then
      return (← demandNeedRecursive address)
    evalAlgOutputCounted callee { next with enteringInvocation := true }
      (ValEnv.shadow env (Algorithm.params callee))) : EvalM CountedResult)
  pure (reCountValueBoundary result)

private theorem user_call_run (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalNeedUserSupply callee cells ctx env).runState s =
      (settled (EvalBody.evalNeedUserSupply evalUnbounded callee cells ctx env)).runState s := by
  show (evalUnbounded (.evalNeedUserSupply callee cells ctx env)).runState s = _
  rw [production_is_settled]; rfl

private theorem nested_complete {α : Type} {m : EvalM α} {s t : EvalState} {a : α} (h : m.runState s = (.ok a, t)) :
    (withNestedMissingOutput m).runState s = (.ok a, t) := by
  unfold withNestedMissingOutput
  rw [EvalM.bind_runState, evalAttempt_runState_of_complete _ _ _ (.ok a) h]; rfl

private theorem nested_failure {α : Type} {m : EvalM α} {s t : EvalState} {e : Error}
    (h : m.runState s = (.error e, t)) :
    (withNestedMissingOutput m).runState s = (.error e.nestMissingOutput, t) := by
  unfold withNestedMissingOutput
  rw [EvalM.bind_runState, evalAttempt_runState_of_complete _ _ _ (.error e) h]; rfl

/-- **A CALL THE ALGEBRA DOES NOT BIND** fails in the call's binding step, whatever its body, context and
    environment: the same arity mismatch, in the state the call started from. -/
theorem user_call_rejects {callee : Algorithm} {ps : List Pat} (hl : Legal ps)
    (hcallee : Algorithm.parameterPatterns callee = signature ps) (cells : List Nat) (xs : Supply)
    (hlen : cells.length = xs.length) (hnone : bindArgs ps xs = none) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) :
    (evalNeedUserSupply callee cells ctx env).runState s =
      (.error (.arityMismatch (fixedCount ps) xs.length), s) := by
  have hb := (binding_rejection bindingChannels hl cells xs hlen s).mp hnone
  rw [← user_head_is_the_binder] at hb
  have hn := nested_failure hb
  have : (EvalBody.evalNeedUserSupply evalUnbounded callee cells ctx env).runState s =
      (.error (.arityMismatch (fixedCount ps) xs.length), s) := by
    unfold EvalBody.evalNeedUserSupply EvalBody.evalNeedUserSupplyOutput
    rw [hcallee, signature_head]
    simp only [EvalM.bind_assoc]
    rw [EvalM.bind_runState]
    erw [hn]
    rfl
  rw [user_call_run, settled_run, this]

/-- **A CALL THE BINDER ACCEPTS** goes on from exactly the binder's environment and state. An incomplete rest
    makes the call incomplete; every other outcome of the call is the rest's. -/
theorem user_call_continues {callee : Algorithm} {ps : List Pat} (hl : Legal ps)
    (hcallee : Algorithm.parameterPatterns callee = signature ps) {cells : List Nat} {s t : EvalState}
    {bound : NeedEnv} (hb : Binds ps cells s bound t) (ctx : EvalCtx) (env : ValEnv) :
    (evalNeedUserSupply callee cells ctx env).runState s =
      match (afterBinding callee bound ctx env).runState t with
      | (.error e, u) => (.error e, u)
      | (.ok r, u) => (.ok r, u)
      | (.incomplete, _) => (.incomplete, s) := by
  have hrun := (production_environment bindingChannels hl cells false s bound t).mpr hb
  rw [← user_head_is_the_binder] at hrun
  have : (EvalBody.evalNeedUserSupply evalUnbounded callee cells ctx env).runState s =
      (afterBinding callee bound ctx env).runState t := by
    unfold EvalBody.evalNeedUserSupply EvalBody.evalNeedUserSupplyOutput afterBinding
    rw [hcallee, signature_head]
    simp only [EvalM.bind_assoc]
    rw [EvalM.bind_runState]
    erw [nested_complete hrun]
    rfl
  rw [user_call_run, settled_run, this]
  rcases (afterBinding callee bound ctx env).runState t with ⟨_ | _ | _, _⟩ <;> rfl

private theorem lookup_append {name : Ident} {a : Nat} : ∀ {bound : NeedEnv} (rest : NeedEnv),
    lookupAssoc name bound = some a → lookupAssoc name (bound ++ rest) = some a
  | [], _, h => by cases h
  | (n, b) :: bound, rest, h => by
    by_cases hn : name = n
    · simpa [lookupAssoc, hn] using h
    · simp only [lookupAssoc, hn, ite_false, List.cons_append] at h ⊢
      exact lookup_append rest h

/-- The callee's context finds every bound name at the address the binder bound it to, and entering it touches
    no cell. -/
theorem callee_context (ctx : EvalCtx) (bound : NeedEnv) (s : EvalState) :
    ∃ next, (needBindingContext ctx bound).runState s =
        (.ok next, { s with nextBindingContext := s.nextBindingContext + 1 }) ∧
      ∀ name a, lookupAssoc name bound = some a → lookupAssoc name next.needEnv = some a :=
  ⟨_, rfl, fun _ _ h => lookup_append _ h⟩

/-- **A PARAMETER READ IS THAT READ**: where the context's own binding of `name` is used, the evaluator's value
    of the name is the value its cell holds. -/
theorem parameter_read {name : Ident} {ctx : EvalCtx} (hown : capturedParameter name ctx = .own) {a : Nat}
    (ha : lookupAssoc name ctx.needEnv = some a) {v : Val} {s : EvalState} (hv : Denotes s.needs a v)
    (env : ValEnv) : ∃ t, (evalCounted (.param name) ctx env).runState s = (.ok (value v), t) ∧ ReadOf a v s t := by
  obtain ⟨t, hrun, hread⟩ := demand_denotes a v s hv
  refine ⟨t, ?_, hread⟩
  show (evalUnbounded (.evalCounted (.param name) ctx env)).runState s = _
  rw [production_is_settled]
  show (settled (EvalBody.evalCounted evalUnbounded (.param name) ctx env)).runState s = _
  have hctx : parameterContext name ctx env = pure (ctx, env) := by
    unfold parameterContext capturedParameterActivation?
    rw [hown]; rfl
  rw [settled_run, EvaluatorInstallation.param_arm, hctx, EvalM.pure_bind]
  dsimp only
  rw [ha]
  erw [hrun]

/-! ### The production instance: a callback

A user callback forms its supply from finished values, one Ready cell each, so it is a production operation whose
supply this correspondence represents, with no premise left on the heap. -/

private theorem callback_run (callee : Algorithm) (xs : Supply) (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalUserCallbackCallCounted callee (xs.map value) ctx env).runState s =
      match (evalNeedUserSupply callee (readyCells xs s) ctx env).runState (withReady (xs.map value) s) with
      | (.error e, u) => (.error e, u)
      | (.ok r, u) => (.ok r, u)
      | (.incomplete, _) => (.incomplete, s) := by
  have h : evalUserCallbackCallCounted callee (xs.map value) ctx env =
      settled ((xs.map value).mapM readyNeed >>= fun cells => evalNeedUserSupply callee cells ctx env) :=
    (CallbackEvaluation.production_keeps (.evalUserCallbackCallCounted callee (xs.map value) ctx env)).symm.trans
      (CallbackEvaluation.user_callback_production callee (xs.map value) ctx env)
  rw [h, settled_run, EvalM.bind_runState, ready_allocation]
  simp only [List.length_map]
  unfold readyCells
  rcases (evalNeedUserSupply callee (List.range' s.needs.size xs.length) ctx env).runState
    (withReady (xs.map value) s) with ⟨_ | _ | _, _⟩ <;> rfl

/-- A callback over values the algebra does not bind: the arity mismatch, with the supply allocated and unread. -/
theorem callback_rejects {callee : Algorithm} {ps : List Pat} (hl : Legal ps)
    (hcallee : Algorithm.parameterPatterns callee = signature ps) {xs : Supply} (hnone : bindArgs ps xs = none)
    (ctx : EvalCtx) (env : ValEnv) (s : EvalState) :
    (evalUserCallbackCallCounted callee (xs.map value) ctx env).runState s =
      (.error (.arityMismatch (fixedCount ps) xs.length), withReady (xs.map value) s) := by
  rw [callback_run, user_call_rejects hl hcallee _ xs (by simp [readyCells]) hnone]

/-- A callback over values the algebra binds to `env` goes on from an environment that stands for `env`. -/
theorem callback_continues {callee : Algorithm} {ps : List Pat} (hl : Legal ps)
    (hcallee : Algorithm.parameterPatterns callee = signature ps) {xs : Supply} {env : Env}
    (henv : bindArgs ps xs = some env) (ctx : EvalCtx) (values : ValEnv) (s : EvalState) :
    ∃ bound t, Related t.needs bound env ∧ bound.map Prod.fst = keys ps ∧
      (evalUserCallbackCallCounted callee (xs.map value) ctx values).runState s =
        match (afterBinding callee bound ctx values).runState t with
        | (.error e, u) => (.error e, u)
        | (.ok r, u) => (.ok r, u)
        | (.incomplete, _) => (.incomplete, s) := by
  obtain ⟨bound, t, _, hb, hrel⟩ := binding_related bindingChannels hl (ready_holds xs s) false henv
  refine ⟨bound, t, hrel, hb.names, ?_⟩
  rw [callback_run, user_call_continues hl hcallee hb]
  rcases (afterBinding callee bound ctx values).runState t with ⟨_ | _ | _, _⟩ <;> rfl

/-! ## 6. A repeated name

The correspondence needs distinct names, and fails without them. The algebra has no constraint between two
occurrences of a name: it binds both, positionally. The production binder compares them (NEED-04). On value cells
equal occurrences leave ONE binding, to the FIRST cell, and unequal ones are refused. -/

/-- No callable identity was found at the cell: it was not asked for, or it was and there is none. Every fresh
    cell of a value has this. -/
def Identityless (heap : Array NeedCell) (a : Nat) : Prop :=
  ∀ cell, heap[a]? = some cell → cell.callable = .unprojected ∨ cell.callable = .projected (.ok none)

private theorem project_value_cell {a : Nat} {v : Val} {s : EvalState} (hv : Denotes s.needs a v)
    (hid : Identityless s.needs a) : ∃ t, (bindingChannels.callable a).runState s = (.ok none, t) ∧
      (∀ b w, Denotes s.needs b w → Denotes t.needs b w) ∧
      ∀ b, Identityless s.needs b → Identityless t.needs b := by
  obtain ⟨cell, hc, _⟩ := hv.cell
  have hne : ∀ source caller values, cell.suspension ≠ .expression source caller values := by
    intro source caller vals he
    cases hv with
    | ready hc' hs _ => cases hc.symm.trans hc'; cases hs.symm.trans he
    | collector _ hc' hs _ _ _ => cases hc.symm.trans hc'; cases hs.symm.trans he
  have hrun : (bindingChannels.callable a).runState s = SupplyCorrespondence.Production.projectionRun cell a s :=
    SupplyCorrespondence.Production.projection_run_of_identityless (projectNeedWrittenAt a) a s cell hc hne
  rw [hrun]
  unfold SupplyCorrespondence.Production.projectionRun
  rcases hid cell hc with h | h <;> rw [h]
  · refine ⟨_, rfl, fun b w hw => hw.congr fun c _ cellc u hcc ho _ => ?_, fun b hb cellb hcb => ?_⟩
    · by_cases hca : c = a
      · subst hca
        exact ⟨{ cellc with callable := .projected (.ok none) },
          by simp [NeedControl.Projection.setCallable, Array.getElem?_modify, hcc], rfl, ho⟩
      · exact ⟨cellc, by simp [NeedControl.Projection.setCallable, Array.getElem?_modify, Ne.symm hca, hcc], rfl, ho⟩
    · by_cases hba : b = a
      · subst hba
        simp [NeedControl.Projection.setCallable, Array.getElem?_modify, hc] at hcb
        exact .inr (by rw [← hcb])
      · simp [NeedControl.Projection.setCallable, Array.getElem?_modify, Ne.symm hba] at hcb
        exact hb cellb hcb
  · exact ⟨s, rfl, fun _ _ h => h, fun _ h => h⟩

mutual
/-- A paper value has no position that is still to be read. -/
theorem result_is_concrete : ∀ v : Val, (result v).isLazy = false
  | .atom _ => rfl
  | .seq xs => by rw [result, Result.isLazy]; exact results_are_concrete xs
  | .list xs => by rw [result, Result.isLazy]; exact results_are_concrete xs

theorem results_are_concrete : ∀ xs : List Val, Result.anyIsLazy (results xs) = false
  | [] => rfl
  | x :: xs => by rw [results, Result.anyIsLazy, result_is_concrete x, results_are_concrete xs]; rfl
end

private theorem whole_value {a : Nat} {v : Val} {s : EvalState} (hv : Denotes s.needs a v) :
    ∃ t, (bindingChannels.capabilities.whole a).runState s = (.ok (value v), t) ∧ ReadOf a v s t := by
  obtain ⟨t, hrun, hread⟩ := channel_demand_denotes a v s hv
  refine ⟨t, ?_, hread⟩
  show (bindingChannels.value a >>= fun p => materializeVia bindingChannels.value p.1 >>= fun r =>
    pure (r, p.2)).runState s = _
  rw [EvalM.bind_runState, hrun]
  dsimp only [value, counted]
  rw [LazyCollections.materializeVia_concrete _ _ _ (result_is_concrete v)]
  rfl

private theorem reads_identityless {s t : EvalState} (h : Reads s t) {b : Nat} (hb : Identityless s.needs b) :
    Identityless t.needs b := by
  intro cell hc
  rcases h.2.2 b with he | ⟨cell', v, hc', _, _, he⟩
  · exact hb cell (he.symm.trans hc)
  · cases hc.symm.trans he
    exact hb cell' hc'

private theorem twice_repeated (x : Ident) : needRepeatedNames (head [.name x, .name x]) = [x] := by
  unfold needRepeatedNames
  rw [head_names]
  simp [keys, Pat.key, List.eraseDups_cons]

/-- **ONE NAME TWICE, over value cells** — any two cells, one cell twice included, and every value. Equal values
    leave one binding, to the first cell. Unequal values are refused with the repeated-parameter error. -/
theorem repeated_name_result (x : Ident) {a b : Nat} {v w : Val} {s : EvalState} (ha : Denotes s.needs a v)
    (hb : Denotes s.needs b w) (hia : Identityless s.needs a) (hib : Identityless s.needs b) :
    ∃ t, (v = w → (bindNeedPatterns bindingChannels (head [.name x, .name x]) [a, b]).runState s =
        (.ok (some [(x, a)]), t)) ∧
      (v ≠ w → (bindNeedPatterns bindingChannels (head [.name x, .name x]) [a, b]).runState s =
        (.error (.withContext (repeatedParameterContext x) .badArity), t)) := by
  obtain ⟨s₁, h₁, hd₁, hi₁⟩ := project_value_cell ha hia
  obtain ⟨s₂, h₂, hr₂⟩ := whole_value (hd₁ a v ha)
  obtain ⟨s₃, h₃, hd₃, _⟩ := project_value_cell (hr₂.reads.denotes (hd₁ b w hb))
    (reads_identityless hr₂.reads (hi₁ b hib))
  obtain ⟨s₄, h₄, _⟩ := whole_value (hd₃ b w (hr₂.reads.denotes (hd₁ b w hb)))
  have hrun : (bindNeedPatterns bindingChannels (head [.name x, .name x]) [a, b]).runState s =
      (if value w == value v then .ok (some [(x, a)])
        else .error (.withContext (repeatedParameterContext x) .badArity), s₄) := by
    rw [BinderCore.bindNeedPatterns_eq, BinderCore.bindNeedLevel_eq, BinderCore.needCardinalityGate_eq,
      twice_repeated]
    show ((bindNeedName bindingChannels x a [x] {} false >>= fun r => match r with
        | none => pure none
        | some next => bindNeedName bindingChannels x b [x] next false >>= fun r => match r with
          | none => pure none
          | some next => pure (some next)) >>= fun r => pure (r.map NeedBindState.bound)).runState s = _
    rw [BinderCore.bindNeedName_eq]
    simp only [List.contains_cons, BEq.rfl, Bool.true_or, ite_true, EvalM.bind_assoc]
    rw [EvalM.bind_runState, h₁]
    simp only [NeedBindState.groupOf, lookupAssoc, EvalM.bind_assoc]
    rw [EvalM.bind_runState, h₂]
    simp only [EvalM.pure_bind]
    rw [BinderCore.bindNeedName_eq]
    simp only [List.contains_cons, BEq.rfl, Bool.true_or, ite_true, EvalM.bind_assoc]
    rw [EvalM.bind_runState, h₃]
    simp only [NeedBindState.groupOf, NeedBindState.withFirst, List.filter_nil, List.nil_append, lookupAssoc, ite_true,
      EvalM.bind_assoc]
    rw [EvalM.bind_runState, h₄]
    dsimp only
    cases value w == value v <;> rfl
  refine ⟨s₄, fun h => ?_, fun h => ?_⟩
  · rw [hrun, h, beq_self_eq_true]; rfl
  · have : (value w == value v) = false := by
      rw [← Bool.not_eq_true]
      intro he
      exact h (value_injective ((RepeatedNameLaws.counted_beq_iff _ _).mp he)).symm
    rw [hrun, this]; rfl

/-- The algebra binds both occurrences, whatever the values. -/
theorem algebra_binds_both (x : Ident) (v w : Val) : bindArgs [.name x, .name x] [v, w] = some [(x, v), (x, w)] := rfl

/-- **THE COUNTEREXAMPLE, at production**, from every state: for every two different values the algebra binds and
    the production call side refuses. So `binding_result` does not extend to repeated names. -/
theorem repeated_name_counterexample (x : Ident) {v w : Val} (h : v ≠ w) (s : EvalState) :
    (bindArgs [.name x, .name x] [v, w]).isSome = true ∧
      ((bindReady [.name x, .name x] [v, w]).runState s).1 =
        .error (.withContext (repeatedParameterContext x) .badArity) := by
  have hi : ∀ a, s.needs.size ≤ a → Identityless (withReady ([v, w].map value) s).needs a := by
    intro a ha cell hc
    rw [withReady, Array.getElem?_append_right ha] at hc
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact .inl rfl
  obtain ⟨t, _, hne⟩ := repeated_name_result x (ready_denotes [v, w] s (i := 0) rfl)
    (ready_denotes [v, w] s (i := 1) rfl) (hi _ (Nat.le_add_right _ _)) (hi _ (Nat.le_add_right _ _))
  refine ⟨rfl, ?_⟩
  rw [bindReady_run]
  exact congrArg Prod.fst (hne h)

/-- With equal values the production environment has one entry where the algebra has two. -/
theorem repeated_name_representative (x : Ident) (v : Val) (s : EvalState) :
    ((bindReady [.name x, .name x] [v, v]).runState s).1 = .ok (some [(x, s.needs.size)]) := by
  have hi : ∀ a, s.needs.size ≤ a → Identityless (withReady ([v, v].map value) s).needs a := by
    intro a ha cell hc
    rw [withReady, Array.getElem?_append_right ha] at hc
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact .inl rfl
  obtain ⟨t, heq, _⟩ := repeated_name_result x (ready_denotes [v, v] s (i := 0) rfl)
    (ready_denotes [v, v] s (i := 1) rfl) (hi _ (Nat.le_add_right _ _)) (hi _ (Nat.le_add_right _ _))
  rw [bindReady_run]
  exact congrArg Prod.fst (heq rfl)

end KatLang.BindingResults
