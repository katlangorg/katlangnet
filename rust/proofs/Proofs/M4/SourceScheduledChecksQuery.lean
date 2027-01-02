import Proofs.M4.SourceScheduledChecksAllowance
import Proofs.M4.SourceScheduledChecksTargets

/-! The queries of the collection. Its map names the analyzed expression
behind a rewritten one, and the published facts answer for that one. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- The final program beside its map and the published facts. -/
structure Mapped (p g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (map : overlay.Map) : Prop extends View p g s f where
  names : g.names = p.names
  places : map.places.val.length = g.nodes.val.length
  origins : ∀ q ∈ map.places.val, ∀ n, q.origin = .Written n → n.val < p.nodes.val.length
  routes : ∀ q ∈ map.places.val, ∀ m, q.route = .Declared m → m.val < p.members.val.length
  recovered : Aligned f.recovered ∧ ∀ m ∈ f.recovered.entries.val, m.val < p.members.val.length
  spare : f.offers.answers.entries.val.length + 304 ≤ Usize.max
  wide : (Access.physical g s).length = g.bodies.val.length
  chains : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}

theorem Mapped.at_runs (h : Mapped p g s f map) {n : graph.Node} (low : n.val < g.nodes.val.length) :
    overlay.Map.at map n ⦃ q => map.places.val[n.val]? = some q ⦄ := by
  have read := List.getElem?_eq_getElem (h.places ▸ low : n.val < map.places.val.length)
  exact returns (x := map.places.val[n.val]'(h.places ▸ low))
    (by simp [overlay.Map.at,fetch,read]) read

theorem Mapped.source_runs (h : Mapped p g s f map) {n : graph.Node}
    (low : n.val < g.nodes.val.length) :
    overlay.Map.source map n ⦃ o => ∀ raw, o = some raw → raw.val < p.nodes.val.length ∧
      ∃ q, map.places.val[n.val]? = some q ∧ q.origin = .Written raw ⦄ := by
  unfold overlay.Map.source
  go h.at_runs low as q read
  cases eq : q.origin
  case Written raw =>
    refine returns rfl fun x same => ?_
    cases Option.some.inj same
    exact ⟨h.origins q (List.mem_of_getElem? read) _ eq,q,read,eq⟩
  all_goals exact returns rfl (by simp)

theorem reference_low (h : Held p f) {n : graph.Node} (low : n.val < p.nodes.val.length) :
    «structure».Facts.reference f n ⦃ r => Refers p r ⦄ := by
  have read := List.getElem?_eq_getElem (h.references ▸ low : n.val < f.references.val.length)
  exact returns (x := f.references.val[n.val]'(h.references ▸ low))
    (by simp [«structure».Facts.reference,fetch,read]) (h.refers _ (List.mem_of_getElem? read))

theorem Mapped.selection_runs (h : Mapped p g s f map) {n : graph.Node}
    (low : n.val < g.nodes.val.length) :
    exposure.paths.selection f map n ⦃ r => Selected p r ⦄ := by
  unfold exposure.paths.selection
  go h.source_runs low as o found
  cases o with
  | none => exact returns rfl trivial
  | some raw =>
    dsimp only
    go reference_low h.held (found raw rfl).1 as r ok
    exact returns rfl ok.resolution

theorem View.completed_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) (n : graph.Name) :
    scope.Scopes.completed s g i n ⦃ _ => True ⦄ := by
  unfold scope.Scopes.completed
  go level_runs v.ground low as l _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  refine via (fun _ => True) ?_ fun ps _ => ?_
  · split
    · quick
    · go v.body low as a _
      quick
  · go index_runs v.ground.captures ps n as o _
    quick

theorem Mapped.recovered_runs (h : Mapped p g s f map) {m : graph.Member}
    (low : m.val < p.members.val.length) :
    «structure».Facts.recovered_member f g m ⦃ r => r.val < p.members.val.length ⦄ := by
  unfold «structure».Facts.recovered_member scope.Index.len
  simp only [bind_ok]
  split
  · go h.property low as q _
    go index_runs h.recovered.1 q.owner q.name as o hit
    cases o with
    | none => exact returns rfl low
    | some x =>
      obtain ⟨_,_,_,_,_,get⟩ := hit x rfl
      exact returns rfl (h.recovered.2 x (List.mem_of_getElem? get))
  · exact returns rfl low

/-- The receiver after one step. -/
theorem View.stepped_runs (v : View p g s f) {r : «structure».Route} (ok : Routed p r) :
    «structure».queries.Facts.stepped f g r ⦃ _ => True ⦄ := by
  have room := SourceScheduledSettlement.small_max
  have watch (c : «structure».solve.Changes) (free : c.dependencies.val.length < Usize.max)
      (i : graph.Instance) (x : «structure».Namespace) :
      «structure».solve.Changes.observe c i x ⦃ _ _ => True ⦄ := by
    unfold «structure».solve.Changes.observe
    go SourceScheduledSettlement.read_runs c as ⟨_,r⟩ ⟨deps,_⟩
    simp only [uncurry_apply_pair]
    refine via (fun _ => True) (by quick) fun b _ => ?_
    split
    · obtain ⟨w,push,_⟩ := RustM2.push r.dependencies i (by rw [deps]; exact free)
      simp only [«structure».solve.Changes.wait,push,bind_ok]
      exact returns rfl trivial
    · quick
  unfold «structure».queries.Facts.stepped «structure».solve.Changes.new
  simp only [bind_ok]
  refine via (fun _ => True) ?_ fun x _ => by quick
  unfold «structure».queries.Facts.navigated
  cases r
  case Declared m =>
    dsimp only
    go v.property ok as q ⟨low,_⟩
    go summary_runs v.held low as y _
    exact watch _ (by simp; omega) _ _
  case Intrinsic m _ => cases m <;> quick
  case Extension m => cases m <;> quick
  all_goals quick

theorem View.selected_runs (v : View p g s f) {r : «structure».Resolution} (ok : Selected p r) :
    «structure».queries.Facts.selected f g r ⦃ _ => True ⦄ := by
  have room := SourceScheduledSettlement.small_max
  have through (m : graph.Member) (low : m.val < p.members.val.length) :
      «structure».queries.Facts.stepped f g (.Declared m) ⦃ _ => True ⦄ := v.stepped_runs low
  cases r
  case Direct m => exact through m ok
  case Opened i m => exact through m ok
  all_goals
    unfold «structure».queries.Facts.selected «structure».solve.Changes.new
    simp only [bind_ok,«structure».queries.receiver_of_binding]
    quick

private theorem fix_same {α : Type} [Lean.Order.CCPO α] {x y : α → α} (eq : x = y)
    (one : Lean.Order.monotone x) (two : Lean.Order.monotone y) :
    Lean.Order.fix x one = Lean.Order.fix y two := by
  subst eq
  rfl

private theorem exported_same (same : g.members = p.members) :
    «structure».Facts.public_member f g s = «structure».Facts.public_member f p s := by
  have one : graph.Graph.property g = graph.Graph.property p := by
    funext m
    unfold graph.Graph.property
    rw [same]
  funext i n
  unfold «structure».Facts.public_member
  rw [one]

private theorem count_same (same : g.members = p.members) :
    «structure».opens.Facts.count_loop f g s = «structure».opens.Facts.count_loop f p s := by
  funext i n a e c k
  delta «structure».opens.Facts.count_loop «structure».opens.Facts.count_loop.mutual
  refine congrFun (congrFun (congrFun (fix_same ?_ _ _) _) _) _
  funext loop c k i
  rw [exported_same same]

/-- The open lookup reads the program only through its declarations. -/
private theorem opened_same (same : g.members = p.members) (o : Option graph.Instance) :
    «structure».opens.Facts.opened_loop o f g s = «structure».opens.Facts.opened_loop o f p s := by
  have all : «structure».opens.Facts.offers f g s = «structure».opens.Facts.offers f p s := by
    funext i n a
    unfold «structure».opens.Facts.offers «structure».opens.Facts.count
    rw [count_same same]
  funext n e b
  delta «structure».opens.Facts.opened_loop «structure».opens.Facts.opened_loop.mutual
  refine congrFun (congrFun (congrFun (fix_same ?_ _ _) _) _) _
  funext loop o e b
  rw [all]

theorem allocated_runs (m : budget.Meter) (a : Usize) :
    budget.Meter.allocate m a ⦃ _ u => Later m u ⦄ := by
  unfold budget.Meter.allocate
  simp only [lift,bind_ok]
  split
  · obtain ⟨u,run,bad,same,most,used,seen⟩ := halted m (.Storage m.max_storage)
    rw [run]
    simp only [bind_ok]
    exact returns rfl ⟨fun off => (bad off).elim,by rw [same],by simp [left,most,used],seen.le⟩
  · next free =>
    have fits : m.storage.val + a.val ≤ m.max_storage.val ∨ a.val = 0 := by
      have := RustM3.sub_val m.max_storage m.storage
      have : ¬ a.val > (core.num.Usize.saturating_sub m.max_storage m.storage).val := by scalar_tac
      omega
    have top : m.max_storage.val ≤ Usize.max := by scalar_tac
    have most : m.storage.val ≤ Usize.max := by scalar_tac
    simp only [bind_ok]
    refine returns rfl ⟨id,?_,le_rfl,le_rfl⟩
    dsimp only
    rw [RustM3.add_val _ _ (by omega)]
    omega

private theorem settle_runs (e : «structure».solve.Changes) (m : budget.Meter) :
    «structure».solve.Changes.settle e m ⦃ _ u => Later m u ⦄ := by
  unfold «structure».solve.Changes.settle
  go SourceScheduledChecks.read_runs m e.reads as ⟨b,u⟩ ⟨_,l,_⟩
  simp only [uncurry_apply_pair]
  split
  · have scaled : budget.scale e.kept 3#usize ⦃ _ => True ⦄ := by
      unfold budget.scale
      quick
    go scaled as i _
    obtain ⟨⟨x,w⟩,run,more⟩ := finishes (allocated_runs u i)
    exact returns run (l.trans more)
  · exact returns rfl l

/-- A lookup in the finished scopes charges what it consults. -/
theorem Mapped.finished_runs (h : Mapped p g s f map) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {n : graph.Name} (word : n.val < p.names.words.val.length)
    (m : budget.Meter) :
    «structure».queries.Facts.finished f g s i n m ⦃ r u => Selected p r ∧ Later m u ⦄ := by
  have climb := h.ground.climb i low
  have wide := h.spare
  unfold «structure».queries.Facts.finished scope.Scopes.select
  go select_runs h.ground climb n .Lexical as o chosen
  cases o with
  | some d => cases d with
    | Parameter id b => exact returns rfl ⟨trivial,.refl m⟩
    | Property id x => exact returns rfl ⟨chosen,.refl m⟩
  | none =>
    dsimp only
    refine via (fun _ => True) (by unfold budget.Meter.unread; quick) fun a _ => ?_
    unfold «structure».solve.Changes.new
    simp only [bind_ok]
    unfold «structure».opens.Facts.opened
    rw [opened_same h.members]
    have fuel : Fuel p (f.offers.answers.entries.val.length,0) 302
        f.offers.provided.entries.val.length f
        ⟨false,alloc.vec.Vec.new graph.Instance,0#usize,a,
          alloc.vec.Vec.new «structure».opens.Answer,0#usize⟩ (0+302) :=
      ⟨by simp; omega,by simp,by simp; omega,by simp,by simp,le_rfl,by simp,by simp⟩
    go opened_runs h.ground h.held word climb _ false fuel as ⟨r,e⟩ ⟨lent,_⟩
    simp only [uncurry_apply_pair]
    go settle_runs e m as ⟨x,u⟩ l
    exact returns rfl ⟨lent.selected,l⟩

end RustM4.Configured.SourceScheduledChecks
