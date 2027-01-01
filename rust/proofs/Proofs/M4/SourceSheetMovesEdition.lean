import Proofs.M4.SourceSheetMovesInstallation

/-! One execution of the selected order. A body with one output
has no additional holder to publish. After publication the final
alias test still inspects the installed parameters. -/

namespace RustM4.Sheet.SourceSheetMoves.Pages

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open signature (Selection)
open rewrite (Rewrites)

variable {s : scope.Scopes} {sel : Selection} {w w' : Rewrites} {id : graph.Instance}
  {meter clock : budget.Meter} {l : scope.Level} {x : graph.Algorithm}
variable {f : «structure».Facts} {vs : alloc.vec.Vec graph.Node} {p : graph.Patterns}
  {ids : List graph.Instance}

def sequence (sel : Selection) (id : graph.Instance) :=
  ((sel.system.rows.val[id.val]?).map (·.val)).getD []

structure Entry (b : graph.Graph) (s : scope.Scopes) (sel : Selection) (f : «structure».Facts)
    (id : graph.Instance) : Prop where
  scope : ∃ l, s.levels.val[id.val]? = some l ∧ l.region = 0#usize ∧
    ∃ r, l.written.val = [⟨r,id,.Output 0#usize⟩]
  key : ∃ vs, sel.system.rows.val[id.val]? = some vs
  body : ∃ x n p, Single b id x n ∧ Head b sel f id x p ∧ n ∈ sequence sel id ∧
    ∀ i ∈ sequence sel id, Simple b i ∧ Ordinary sel i {x with parameters := p}
  closed : ∀ i ∈ sequence sel id, ∀ j ∈ kids b i, j ∈ sequence sel id
  ordered : InOrder b (sequence sel id)
  size : (sequence sel id).length ≤ 1570000 ∧ cost b (sequence sel id) ≤ 4710000

def Header (b h : graph.Graph) (id : graph.Instance) (x y : graph.Algorithm) :=
  y.kind = x.kind ∧ y.opens = x.opens ∧
  (x.kind = .Written ∨ x.kind = .Native .Namespace → y.parameters = x.parameters) ∧
  (id = 0#usize → Vacant b x → Vacant h y)

structure WrittenBody (b h : graph.Graph) (sel : Selection) (id : graph.Instance)
    (m : overlay.Map) : Prop where
  record : ∀ x, b.bodies.val[id.val]? = some x → ∃ y,
    h.bodies.val[id.val]? = some y ∧ Header b h id x y ∧ Carried b h (dest m) x.output y.output
  copies : ∀ n ∈ sequence sel id, Copy b h (dest m) n (dest m n)
  names : ∀ n ∈ sequence sel id, ∀ e, b.nodes.val[n.val]? = some e →
    (Flat e.term ∨ ∃ k, e.term = .Parameter k) → dest m n = n

structure Edition (b g : graph.Graph) (m : overlay.Map) (sel : Selection) (id : graph.Instance)
    (h : graph.Graph) (u : overlay.Map) : Prop where
  growth : Growth g h 3140001 4710001
  stored : Stored b h u
  done : WrittenBody b h sel id u
  fixed : ∀ i : graph.Node, i.val < b.nodes.val.length → i ∉ sequence sel id →
    dest u i = dest m i
  other : ∀ j : graph.Instance, id ≠ j → h.bodies.val[j.val]? = g.bodies.val[j.val]?

private theorem named {e} (st : Stored b g m) (scan : Scan Children b xs m g u h)
    (hit : n ∈ xs) (get : b.nodes.val[n.val]? = some e)
    (term : Flat e.term ∨ ∃ k, e.term = .Parameter k) : dest u n = n := by
  obtain ⟨_,_,_,_,pre,_,run,_,_⟩ := scan.seen _ hit
  rw [Children,overlay.Map.children,(Admit.expr_iff ..).mpr (pre.tables.1 _ _ (st.under.read get)),
    bind_ok] at run
  rcases term with flat|⟨k,t⟩
  · generalize e.term = t at run flat
    cases flat <;> exact (Prod.mk.inj (Result.ok_injective run)).1.symm
  rw [t] at run
  exact (Prod.mk.inj (Result.ok_injective run)).1.symm

set_option maxHeartbeats 1000000 in
theorem edition (entry : Entry b s sel f id) (st : Stored b g m)
    (now : g.bodies.val[id.val]? = b.bodies.val[id.val]?) (clear : meter.failure = none)
    (run : Rewrites.body w g m s sel id meter = .ok (w',h,u,clock))
    (check : rewrite.alias h u f sel id = .ok z) :
    Edition b g m sel id z u ∧ w = w' ∧ meter = clock := by
  obtain ⟨l,level,_,r,written⟩ := entry.scope
  obtain ⟨vs,chosen⟩ := entry.key
  obtain ⟨x,n,p,one,head,_,uses⟩ := entry.body
  have eq : sequence sel id = vs.val := by simp [sequence,chosen]
  rw [eq] at uses
  rw [Rewrites.body] at run
  obtain ⟨⟨w₁,d⟩,start,run⟩ := returned run
  obtain ⟨rfl,first,own,other⟩ := install head one (now.trans one.read) st.under start
  have st₁ := st.later first (.refl _)
  simp only [uncurry_apply_pair,fetch,deref_val,chosen,bind_ok] at run
  obtain ⟨⟨w₂,e,v,t⟩,walk,run⟩ := returned run
  have step := rewrite_scan (s := s) (w := w) (vs := vs) uses vs.val.length
    (alloc.vec.Vec.len vs) _ _ rfl le_rfl st₁ own clear walk
  rw [List.take_length,←eq] at step
  obtain ⟨scan,rfl,rfl⟩ := step
  simp only [uncurry_apply_pair,(Configured.SourceScheduledTables.level_iff l).mpr level,
    bind_ok] at run
  obtain ⟨it,iter,run⟩ := returned run
  have rest : Rest it [⟨r,id,.Output 0#usize⟩] := by
    rw [←Result.ok_injective iter]
    simp [Rest,written]
  obtain ⟨next,get,tail⟩ := more rest
  rw [Rewrites.body_loop2,get,bind_ok] at run
  simp only [uncurry_apply_pair,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at run
  rw [Rewrites.body_loop2,exhausted tail,bind_ok] at run
  simp only [uncurry_apply_pair,bind_ok] at run
  obtain ⟨y,emit,run⟩ := returned run
  cases Result.ok_injective run
  have pub := publish_edges (b := b) (x := {x with parameters := p}) (n := n)
    (by rw [scan.bodies]; exact own)
    (by exact ⟨one.valid.1,one.valid.2.1,head.low,one.valid.2.2.2⟩) one.opens one.out one.low
    scan.stored emit
  obtain ⟨t,record,ns,row,moved,fixed⟩ := pub.here
  have last := scan.stored.later pub.growth (.refl _)
  cases alias_fixed head last.under record check
  obtain ⟨size,count⟩ := entry.size
  refine ⟨⟨((first.trans scan.growth).trans pub.growth).weaken (by omega) (by omega),last,
    ⟨?_,?_,fun _ hit _ get form => named st₁ scan hit get form⟩,
    scan.fixed,?_⟩,rfl,rfl⟩
  · intro a read
    cases Option.some.inj (read.symm.trans one.read)
    cases same_row one.out row
    refine ⟨_,record,⟨rfl,rfl,head.stable,?_⟩,[n],one.out,moved,fixed⟩
    intro root _
    obtain ⟨ps,hit,nil⟩ := head.root root
    exact ⟨ps,before last.under.patterns hit,nil⟩
  · exact fun _ mem => (scan.copies entry.ordered _ mem).later pub.growth fun _ _ => rfl
  intro j ne
  rw [pub.other j ne,scan.bodies,other j ne]

end RustM4.Sheet.SourceSheetMoves.Pages
