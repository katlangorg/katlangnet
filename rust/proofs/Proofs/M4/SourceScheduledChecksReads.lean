import Proofs.M4.SourceScheduledChecksPaths
import Proofs.M4.SourceScheduleArena
import Proofs.M4.SourceScheduledSettlementSteps
import Proofs.M4.SourceScheduledSettlementNames
import Proofs.M4.SourceScheduledSettlementReads

/-! Every check starts at an expression of the analyzed program and reads
it in the final one. The two agree on all of them, because the rewriting
only appends. A lone row of a waiting body is the one place where the
checks follow a rewritten expression. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel Ownership SourceScheduledSettlement
open RustM2

/-- The analyzed program `p` beside the final one. -/
structure View (p g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) : Prop where
  ground : Ground p s 302
  held : Held p f
  nodes : p.nodes.val <+: g.nodes.val
  members : g.members = p.members
  count : g.bodies.val.length = p.bodies.val.length
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, Host.Storage.TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  small : p.bodies.val.length < Usize.max
  owners : ∀ m ∈ p.members.val, m.owner.val < p.bodies.val.length
  declared : ∀ a ∈ g.bodies.val, ∀ m ∈ a.properties.val, m.val < p.members.val.length
  directive : f.prelude.directive.val < p.members.val.length
  misses : ∀ x ∈ f.summaries.val, Within p x.direct_miss
  seats : ∀ l ∈ s.levels.val, Seated p l
  upward : ∀ i : graph.Instance, i.val < p.bodies.val.length → ∃ k, Upward s k (some i)
  finite : ∀ (i : graph.Instance) y x v, f.summaries.val[i.val]? = some y → y.row ≠ none →
    g.bodies.val[i.val]? = some x → g.rows.val[x.output.val]? = some v → ∀ n ∈ v.val, Finite g n

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-- Close goals that only ask for a value. -/
scoped syntax "quick" : tactic
macro_rules
  | `(tactic| quick) => `(tactic| first
    | exact returns rfl trivial
    | (split <;> quick)
    | (dsimp only; quick)
    | (refine via (fun _ => True) (returns rfl trivial) fun _ _ => ?_; quick))

/-- Take the known result of the first call and leave the rest as it is. -/
scoped syntax "go " term " as " (ppSpace colGt rintroPat)+ : tactic
macro_rules
  | `(tactic| go $t as $p*) => `(tactic|
    (obtain ⟨x,run,hit⟩ := finishes $t
     rw [run,bind_ok]
     clear run
     revert x hit
     rintro $p*))

theorem View.up (v : View p g s f) {n : Nat} {e} (read : p.nodes.val[n]? = some e) :
    g.nodes.val[n]? = some e := by
  obtain ⟨t,eq⟩ := v.nodes
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem View.expr (v : View p g s f) {n : graph.Node} (h : Written p n) :
    graph.Graph.expr g n ⦃ e => p.nodes.val[n.val]? = some e ∧ Sound p e.term ⦄ := by
  obtain ⟨e,read,sound⟩ := h.sound
  exact returns ((Admit.expr_iff ..).mpr (v.up read)) ⟨read,sound⟩

theorem stored_runs {n : graph.Node} (low : n.val < g.nodes.val.length) :
    graph.Graph.expr g n ⦃ e => g.nodes.val[n.val]? = some e ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns ((Admit.expr_iff ..).mpr read) read

theorem View.low (v : View p g s f) {n : graph.Node} (low : n.val < p.nodes.val.length) :
    n.val < g.nodes.val.length := low.trans_le v.nodes.length_le

theorem View.body (v : View p g s f) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    graph.Graph.body g i ⦃ a => g.bodies.val[i.val]? = some a ∧
      Host.Bounds.Body g g.bodies.val.length a ⦄ := by
  have read := List.getElem?_eq_getElem (v.count ▸ low : i.val < g.bodies.val.length)
  exact returns ((Admit.body_iff ..).mpr read) ⟨read,v.bodies _ (List.mem_of_getElem? read)⟩

theorem View.property (v : View p g s f) {m : graph.Member} (low : m.val < p.members.val.length) :
    graph.Graph.property g m ⦃ q => q.body.val < p.bodies.val.length ∧
      q.owner.val < p.bodies.val.length ⦄ := by
  obtain ⟨q,read⟩ : ∃ q, g.members.val[m.val]? = some q :=
    ⟨_,List.getElem?_eq_getElem (v.members ▸ low : m.val < g.members.val.length)⟩
  have mem := List.mem_of_getElem? read
  rw [v.members] at mem
  exact returns ((Admit.property_iff ..).mpr read) ⟨v.ground.members _ mem,v.owners _ mem⟩

theorem items_runs {i : graph.Patterns} (low : i.val < g.patterns.val.length) :
    graph.Graph.items g i ⦃ _ => True ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns (by simp [graph.Graph.items,fetch,deref_val,read]; rfl) trivial

theorem bundle_runs {i : graph.Rows} (low : i.val < g.rows.val.length) :
    graph.Graph.bundle_items g i ⦃ xs => ∃ r, g.rows.val[i.val]? = some r ∧ xs.val = r.val ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns (x := alloc.vec.Vec.deref (g.rows.val[i.val]))
    (by simp [graph.Graph.bundle_items,fetch,deref_val,read]) ⟨_,read,deref_val _⟩

theorem only_runs {i : graph.Rows} (low : i.val < g.rows.val.length) :
    graph.Graph.only g i ⦃ o => ∀ n, o = some n →
      ∃ r, g.rows.val[i.val]? = some r ∧ n ∈ r.val ⦄ := by
  unfold graph.Graph.only
  step with bundle_runs low as ⟨xs,r,read,eq⟩
  split
  · step with get_runs as ⟨o,got⟩
    cases o with
    | none => exact returns rfl (by simp)
    | some n =>
      refine returns rfl fun m same => ⟨r,read,?_⟩
      cases Option.some.inj same
      rw [← eq]
      exact List.mem_of_getElem? got.symm
  · exact returns rfl (by simp)

theorem parent_low (q : Ground p s 302) {i j : graph.Instance} {l : scope.Level}
    (low : i.val < p.bodies.val.length) (read : s.levels.val[i.val]? = some l)
    (above : l.parent = some j) : j.val < p.bodies.val.length := by
  cases q.climb i low with
  | up read' rest =>
    cases Option.some.inj (read.symm.trans read')
    exact Climb.inside q (above ▸ rest)

/-! The walks along written receivers, on the final program. -/

private theorem plain_loop (v : View p g s f) : ∀ h (n : graph.Node), h ≤ 1024 → Tall p h n →
    «structure».plain_loop g n ⦃ m => Tall p h m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole := t
    obtain ⟨e,read,_⟩ := t.sound le
    rw [«structure».plain_loop.eq_def,(Admit.expr_iff ..).mpr (v.up read),bind_ok]
    cases t with
    | intro read' grace _ _ _ _ =>
      cases Option.some.inj (read.symm.trans read')
      cases eq : e.term
      case Grace m a b =>
        obtain ⟨z,run,ok⟩ := finishes (ih m (by omega) (grace m a b eq))
        exact returns run (ok.weaken (Nat.le_succ h))
      all_goals exact returns rfl whole

theorem View.plain (v : View p g s f) {n : graph.Node} {h : Nat} (le : h ≤ 1024) (t : Tall p h n) :
    «structure».plain g n ⦃ m => Tall p h m ⦄ := plain_loop v h n le t

private theorem route_loop (v : View p g s f) : ∀ h (n : graph.Node) (x : walk.Pending graph.Node)
    (m : Nat), h + m ≤ 1024 → Tall p h n → SourceScheduledSettlement.Stack (Written p) m x →
    «structure».opens.Facts.path_loop g x n ⦃ a z => Written p a ∧ SourceScheduledSettlement.Stack (Written p) 1024 z ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ t; cases t
  | succ h ih =>
    intro n x m le t stack
    have whole : Written p n := t.weaken (by omega)
    obtain ⟨e,read,_⟩ := whole.sound
    rw [«structure».opens.Facts.path_loop.eq_def,(Admit.expr_iff ..).mpr (v.up read),bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => exact returns rfl ⟨whole,stack.weaken (by omega)⟩
      | none =>
        step with push_runs stack (by have := SourceScheduledSettlement.small_max; omega) whole as ⟨z,ok⟩
        exact ih r z (m+1) (by omega) down ok
    all_goals exact returns rfl ⟨whole,stack.weaken (by omega)⟩

theorem View.path (v : View p g s f) {n : graph.Node} (h : Written p n) :
    «structure».opens.Facts.path g n ⦃ a z => Written p a ∧ SourceScheduledSettlement.Stack (Written p) 1024 z ⦄ := by
  unfold «structure».opens.Facts.path
  step with stack_new (Written p) as ⟨x,ok⟩
  exact route_loop v 1024 n x 0 le_rfl h ok

private theorem names_loop (v : View p g s f) : ∀ h (n : graph.Node) (x : walk.Pending graph.Name)
    (m : Nat), h + m ≤ 1024 → Tall p h n → SourceScheduledSettlement.Stack (fun _ => True) m x →
    «structure».deferred.Facts.fixed_loop0 g x n ⦃ z a => Written p a ∧
      SourceScheduledSettlement.Stack (fun _ => True) 1024 z ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ t; cases t
  | succ h ih =>
    intro n x m le t stack
    have whole : Written p n := t.weaken (by omega)
    obtain ⟨e,read,_⟩ := whole.sound
    rw [«structure».deferred.Facts.fixed_loop0.eq_def,(Admit.expr_iff ..).mpr (v.up read),bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => exact returns rfl ⟨whole,stack.weaken (by omega)⟩
      | none =>
        step with push_runs stack (by have := SourceScheduledSettlement.small_max; omega) trivial as ⟨z,ok⟩
        step with v.plain (by omega) down as ⟨a,low⟩
        exact ih a z (m+1) (by omega) low ok
    all_goals exact returns rfl ⟨whole,stack.weaken (by omega)⟩

theorem View.names (v : View p g s f) {n : graph.Node} (h : Written p n)
    {x : walk.Pending graph.Name} (stack : SourceScheduledSettlement.Stack (fun _ => True) 0 x) :
    «structure».deferred.Facts.fixed_loop0 g x n ⦃ z a => Written p a ∧
      SourceScheduledSettlement.Stack (fun _ => True) 1024 z ⦄ := names_loop v 1024 n x 0 le_rfl h stack

/-- The head of a rewritten row, along its finite chain. -/
theorem static_path_runs {n : graph.Node} (h : Finite g n) :
    «structure».static_path g n ⦃ _ => True ⦄ := by
  have walk : «structure».queries.head_loop g false n ⦃ m => m.val < g.nodes.val.length ⦄ := by
    induction h with
    | @intro n e read next ih =>
      have low := (List.getElem?_eq_some_iff.mp read).choose
      rw [«structure».queries.head_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
      cases eq : e.term
      case Dot m k x o c =>
        cases o with
        | some _ => exact returns rfl low
        | none =>
          simp only [Bool.false_eq_true,↓reduceIte]
          exact ih m k x c eq
      all_goals exact returns rfl low
  unfold «structure».static_path «structure».queries.head
  simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
  step with walk as ⟨m,low⟩
  step with stored_runs low as ⟨e⟩
  quick

/-- The table of names is only asked whether it knows one. -/
theorem View.lone (v : View p g s f) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    «structure».queries.Facts.lone f i ⦃ o => ∃ y, f.summaries.val[i.val]? = some y ∧
      o = y.row ∧ ∀ n, o = some n → Written p n ⦄ := by
  unfold «structure».queries.Facts.lone
  step with summary_runs v.held low as ⟨y,read,ok⟩
  ends ⟨y,read,rfl,ok.row⟩

theorem View.unbraced (v : View p g s f) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    «structure».unbraced g i ⦃ _ => True ⦄ := by
  obtain ⟨a,run,_,ok⟩ := finishes (v.body low)
  rw [«structure».unbraced,run,bind_ok]
  split
  · quick
  generalize core.option.Option.is_none a.module = b
  cases b with
  | false => exact returns rfl trivial
  | true =>
    simp only [↓reduceIte,alloc.vec.Vec.is_empty,bind_ok]
    split
    · step with bundle_runs ok.1 as ⟨xs⟩
      quick
    · quick

end RustM4.Configured.SourceScheduledChecks
