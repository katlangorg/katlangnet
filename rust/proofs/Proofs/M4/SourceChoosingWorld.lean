import Proofs.M4.SourceReachedSettlement
import Relations.M4.Children

/-! What signature selection reads and never changes: the detected program,
its scopes, the settled facts and the place of every expression. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- The source expressions that a selection may look up. Their graces,
called functions, receivers and stored fallbacks belong to them. -/
structure Sources (g : graph.Graph) (f : «structure».Facts) (R : graph.Node → Prop) : Prop where
  low : ∀ n, R n → n.val < f.references.val.length
  walk : ∀ n, R n → Written g n
  grace : ∀ n e m a b, R n → g.nodes.val[n.val]? = some e → e.term = .Grace m a b → R m
  call : ∀ n e m r, R n → g.nodes.val[n.val]? = some e → e.term = .Call m r → R m
  dot : ∀ n e m k x o c, R n → g.nodes.val[n.val]? = some e → e.term = .Dot m k x o c → R c

/-- The fixed input of a selection. -/
structure World (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
    (R : graph.Node → Prop) : Prop where
  sources : Sources g f R
  members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length
  outputs : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length
  levels : s.levels.val.length = g.bodies.val.length
  parents : ∀ l ∈ s.levels.val, ∀ i, l.parent = some i → i.val < g.bodies.val.length
  entered : ∀ l ∈ s.levels.val, ∀ m, l.ingress = some (.Member m) → m.val < g.members.val.length
  owners : ∀ r, some r ∈ s.sites.val → r.owner.val < g.bodies.val.length
  summaries : f.summaries.val.length = g.bodies.val.length
  summed : ∀ x ∈ f.summaries.val, Summed g x
  refers : ∀ r ∈ f.references.val, Refers g r
  recovered : Aligned f.recovered ∧ ∀ m ∈ f.recovered.entries.val, m.val < g.members.val.length
  visible : ∀ i n, i.val < g.bodies.val.length → ∃ o, scope.Scopes.select s i n .Lexical = .ok o

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop}

/-- A stored expression of the detected program, with its place. -/
def Kept (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (n : graph.Node) : Prop :=
  n.val < g.nodes.val.length ∧ ∃ p, t.places.val[n.val]? = some p ∧ ∀ m, p.origin = .Written m → R m

theorem expr_low {n : graph.Node} (h : n.val < g.nodes.val.length) :
    graph.Graph.expr g n ⦃ e => g.nodes.val[n.val]? = some e ⦄ := by
  have read := List.getElem?_eq_getElem h
  exact returns ((Admit.expr_iff ..).mpr read) read

theorem expr_kept {n : graph.Node} (h : Kept g t R n) :
    graph.Graph.expr g n ⦃ e => g.nodes.val[n.val]? = some e ⦄ := expr_low h.1

theorem expr_raw (w : World g s f t R) {n : graph.Node} (h : R n) :
    graph.Graph.expr g n ⦃ e => g.nodes.val[n.val]? = some e ⦄ := expr_low (w.sources.walk n h).low

theorem source_runs {n : graph.Node} (h : Kept g t R n) :
    overlay.Map.source t n ⦃ o => ∀ m, o = some m → R m ⦄ := by
  obtain ⟨_,p,read,known⟩ := h
  unfold overlay.Map.source overlay.Map.at
  simp only [deref_val,fetch,read,bind_ok]
  cases eq : p.origin
  case Written m => exact returns rfl (fun _ h => by cases h; exact known m eq)
  all_goals exact returns rfl (by simp)

theorem reference_raw (w : World g s f t R) {n : graph.Node} (h : R n) :
    «structure».Facts.reference f n ⦃ r =>
      (∀ m, r.resolution = .Direct m → m.val < g.members.val.length) ∧
      (∀ i m, r.resolution = .Opened i m → m.val < g.members.val.length) ∧
      (∀ m, r.route = .Declared m → m.val < g.members.val.length) ∧
      (∀ i, r.receiver = .Known i → i.val < g.bodies.val.length) ∧
      (∀ i, r.receiver = .Runtime (some i) → i.val < g.bodies.val.length) ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, f.references.val[n.val]? = some x := ⟨_,List.getElem?_eq_getElem (w.sources.low n h)⟩
  have ok := w.refers _ (List.mem_of_getElem? read)
  refine returns (x := x) (by simp [«structure».Facts.reference,fetch,deref_val,read]) ⟨?_,?_,?_,?_,?_⟩
  · intro m eq; have := ok.resolution; rwa [eq] at this
  · intro i m eq; have := ok.resolution; rwa [eq] at this
  · intro m eq; have := ok.route; rwa [eq] at this
  · intro i eq; have := ok.receiver; rwa [eq] at this
  · intro i eq; have := ok.receiver; rwa [eq] at this

theorem property_low (w : World g s f t R) {m : graph.Member} (low : m.val < g.members.val.length) :
    graph.Graph.property g m ⦃ p => p.body.val < g.bodies.val.length ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns ((Admit.property_iff ..).mpr read) (w.members _ (List.mem_of_getElem? read))

theorem summary_low (w : World g s f t R) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    «structure».Facts.summary f i ⦃ x =>
      (∀ i, x.endpoint = .Body i → i.val < g.bodies.val.length) ∧
      (∀ i, x.endpoint = .Runtime i → i.val < g.bodies.val.length) ∧
      (∀ i, x.surface = .Known i → i.val < g.bodies.val.length) ∧
      (∀ i, x.surface = .Runtime (some i) → i.val < g.bodies.val.length) ∧
      (∀ n, x.row = some n → n.val < g.nodes.val.length) ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, f.summaries.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (w.summaries ▸ low : i.val < f.summaries.val.length)⟩
  have ok := w.summed _ (List.mem_of_getElem? read)
  refine returns (x := x) (by simp [«structure».Facts.summary,fetch,deref_val,read]) ⟨?_,?_,?_,?_,?_⟩
  · intro i eq; have := ok.endpoint; rwa [eq] at this
  · intro i eq; have := ok.endpoint; rwa [eq] at this
  · intro i eq; have := ok.surface; rwa [eq] at this
  · intro i eq; have := ok.surface; rwa [eq] at this
  · intro n eq; exact (ok.row n eq).low

theorem recovered_low (w : World g s f t R) {m : graph.Member} (low : m.val < g.members.val.length) :
    «structure».Facts.recovered_member f g m ⦃ x => x.val < g.members.val.length ⦄ := by
  unfold «structure».Facts.recovered_member scope.Index.len
  simp only [bind_ok]
  split
  · step with property_low w low as ⟨p,_⟩
    obtain ⟨hit,get,found⟩ := indexed w.recovered.1 p.owner p.name
    rw [get,bind_ok]
    cases hit with
    | none => exact returns rfl low
    | some x =>
      obtain ⟨_,_,_,_,_,here⟩ := (found x).mp rfl
      exact returns rfl (w.recovered.2 _ (List.mem_of_getElem? here))
  · exact returns rfl low

theorem level_low (w : World g s f t R) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    scope.Scopes.level s i ⦃ l => s.levels.val[i.val]? = some l ∧
      ∀ m, l.ingress = some (.Member m) → m.val < g.members.val.length ⦄ := by
  have read := List.getElem?_eq_getElem (w.levels ▸ low : i.val < s.levels.val.length)
  exact returns ((SourceScheduledTables.level_iff _).mpr read)
    ⟨read,w.entered _ (List.mem_of_getElem? read)⟩

theorem body_low (w : World g s f t R) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    graph.Graph.body g i ⦃ a => g.bodies.val[i.val]? = some a ∧
      a.output.val < g.rows.val.length ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns ((Admit.body_iff ..).mpr read) ⟨read,w.outputs _ (List.mem_of_getElem? read)⟩

theorem site_low (w : World g s f t R) (n : graph.Node) :
    scope.Scopes.site s n ⦃ o => ∀ r, o = some r → r.owner.val < g.bodies.val.length ⦄ := by
  unfold scope.Scopes.site
  simp only [deref_val,fetch,bind_ok]
  cases read : s.sites.val[n.val]? with
  | none => exact returns rfl (by simp)
  | some o => exact returns rfl (fun r eq => w.owners r (eq ▸ List.mem_of_getElem? read))

theorem rows_low {i : graph.Rows} (low : i.val < g.rows.val.length) :
    graph.Graph.bundle_items g i ⦃ v => ∃ xs, g.rows.val[i.val]? = some xs ∧ v.val = xs.val ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, g.rows.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  unfold graph.Graph.bundle_items
  simp only [deref_val,fetch,read,bind_ok]
  exact returns rfl ⟨x,rfl,by simp⟩

theorem only_low {i : graph.Rows} (low : i.val < g.rows.val.length) :
    graph.Graph.only g i ⦃ _o => True ⦄ := by
  unfold graph.Graph.only
  step with rows_low low as ⟨v,_⟩
  split
  · rw [fetch,bind_ok]
    split <;> exact returns rfl trivial
  · exact returns rfl trivial

theorem resolution_member (x : «structure».Resolution) :
    «structure».Resolution.member x ⦃ o => ∀ m, o = some m → x = .Direct m ∨ ∃ i, x = .Opened i m ⦄ := by
  unfold «structure».Resolution.member
  cases x
  case Direct m => exact returns rfl (fun _ h => by cases h; exact .inl rfl)
  case Opened i m => exact returns rfl (fun _ h => by cases h; exact .inr ⟨i,rfl⟩)
  all_goals exact returns rfl (by simp)

private theorem plain_loop (w : World g s f t R) : ∀ h (n : graph.Node), h ≤ 1024 → Tall g h n → R n →
    «structure».plain_loop g n ⦃ m => R m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le tall raw
    obtain ⟨e,read,_⟩ := tall.sound le
    rw [«structure».plain_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases tall with
    | intro read' grace _ _ _ _ =>
      cases Option.some.inj (read.symm.trans read')
      cases eq : e.term
      case Grace m a b => exact ih m (by omega) (grace m a b eq) (w.sources.grace n e m a b raw read eq)
      all_goals exact returns rfl raw

/-- The expression under all graces of a source expression. -/
theorem plain_raw (w : World g s f t R) {n : graph.Node} (h : R n) :
    «structure».plain g n ⦃ m => R m ⦄ := plain_loop w 1024 n le_rfl (w.sources.walk n h) h

attribute [scoped step] expr_low source_runs reference_raw property_low summary_low recovered_low
  level_low body_low site_low only_low resolution_member plain_raw

end RustM4.Configured.SourceChoosing
