import Proofs.M4.SourceScheduledResolutionArrange
import Proofs.M4.ScopeAddresses

/-! Questions about a level of an open region. They follow the levels upwards
and the lone rows of referenced bodies. Both ways are finite, because a level
has at most 302 levels above it and no body is followed twice. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».deferred (View Place Shape Question)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d k : Nat}
  {site i : graph.Instance} {n : graph.Node} {p : prelude.Prelude} {x : Place}

/-- What these questions read beside the facts of the order. -/
structure Stored (g : graph.Graph) (s : scope.Scopes) (p : prelude.Prelude) : Prop where
  links : Edges g
  owners : ∀ m ∈ g.members.val, m.owner.val < g.bodies.val.length
  directive : p.directive.val < g.members.val.length
  rows : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l →
    ((∃ m, l.ingress = some (.Member m)) ∨
      ∀ a, g.bodies.val[i.val]? = some a → a.properties.val = []) →
    ∀ r ∈ l.written.val, Written g r.value

theorem directive_runs (links : Edges g) (w : graph.Name) (low : n.val < g.nodes.val.length) :
    modules.directive g w n ⦃ _o => True ⦄ := by
  unfold modules.directive
  have read := List.getElem?_eq_getElem low
  rw [(Admit.expr_iff ..).mpr read,bind_ok]
  generalize g.nodes.val[n.val] = e at read
  cases term : e.term
  case Call c r =>
    obtain ⟨xs,order,ok⟩ := node_links links read
    have inside : c.val < g.nodes.val.length := by
      rw [term] at order ok
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp order
      exact ok.inside (Structural.rowEdge c) List.mem_cons_self
    dsimp only
    rw [(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem inside),bind_ok]
    choices
  all_goals exact returns rfl trivial

private theorem items_runs (links : Edges g) {a : graph.Algorithm} (mem : a ∈ g.bodies.val) :
    (∃ ps, graph.Graph.items g a.parameters = .ok ps) ∧
      ∃ v, g.rows.val[a.opens.val]? = some v ∧
        graph.Graph.bundle_items g a.opens = .ok (alloc.vec.Vec.deref v) := by
  obtain ⟨opens,_,params,_⟩ := links.entries a mem
  have one := List.getElem?_eq_getElem params
  have two := List.getElem?_eq_getElem opens
  exact ⟨⟨_,by simp [graph.Graph.items,fetch,deref_val,one]; rfl⟩,_,two,
    by simp [graph.Graph.bundle_items,fetch,deref_val,two]⟩

private theorem only_runs (links : Edges g) {r : graph.Rows} (low : r.val < g.rows.val.length) :
    graph.Graph.only g r ⦃ o => ∀ n, o = some n → n.val < g.nodes.val.length ⦄ := by
  have read := List.getElem?_eq_getElem low
  have access : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref g.rows.val[r.val]) := by
    simp [graph.Graph.bundle_items,fetch,deref_val,read]
  unfold graph.Graph.only
  rw [access,bind_ok]
  dsimp only
  split
  · simp only [fetch,deref_val,bind_ok]
    cases first : (g.rows.val[r.val]).val[(0#usize : Usize).val]? with
    | none => exact returns rfl (by simp)
    | some m =>
      refine returns rfl fun n hit => ?_
      cases hit
      exact links.rows _ (List.getElem_mem low) _ (List.mem_of_getElem? first)
  · exact returns rfl (by simp)

theorem holder_runs (links : Edges g) (w : graph.Name) {m : graph.Member}
    (low : m.val < g.members.val.length) : modules.discover.holder g m w ⦃ _b => True ⦄ := by
  unfold modules.discover.holder
  rw [(Admit.property_iff ..).mpr (List.getElem?_eq_getElem low),bind_ok]
  have inside := links.members _ (List.getElem_mem low)
  unfold modules.discover.holding
  rw [(Admit.body_iff ..).mpr (List.getElem?_eq_getElem inside),bind_ok]
  have mem := List.getElem_mem inside
  generalize g.bodies.val[(g.members.val[m.val]).body.val] = a at mem
  obtain ⟨⟨ps,params⟩,v,_,opens⟩ := items_runs links mem
  obtain ⟨_,output,_,_⟩ := links.entries a mem
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  dsimp only
  split
  case isFalse => exact returns rfl trivial
  rw [params,bind_ok]
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  rw [opens,bind_ok]
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl trivial
  refine via _ (only_runs links output) (fun o ok => ?_)
  cases o with
  | none => exact returns rfl trivial
  | some n =>
    dsimp only
    refine via _ (directive_runs links w (ok n rfl)) (fun _ _ => ?_)
    split <;> exact returns rfl trivial

private theorem around_loop {o : Option graph.Instance} (up : Climb s k o) :
    ∀ t : scope.Index Unit, Aligned t → t.entries.val.length + k ≤ 1024 →
      «structure».deferred.held_loop0 o s t ⦃ u => Aligned u ⦄ := by
  have wide : 1025 ≤ Usize.max := small_max
  induction up with
  | top k =>
    intro t good _
    rw [«structure».deferred.held_loop0.eq_def]
    exact returns rfl good
  | @up k i l read rest ih =>
    intro t good room
    have level := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
    rw [«structure».deferred.held_loop0.eq_def]
    simp only [level,bind_ok]
    refine via (fun r : scope.Index Unit × graph.Instance =>
      (Aligned r.1 ∧ r.1.entries.val.length + k ≤ 1024) ∧ r.2 = i) ?_ ?_
    · split
      · obtain ⟨fresh,u,put,ok,_,grown⟩ := Ownership.insert good i 0#usize () (by omega)
        rw [put,bind_ok]
        refine returns rfl ⟨⟨ok,?_⟩,rfl⟩
        cases fresh with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at grown
          dsimp only
          rw [grown]
          omega
        | true =>
          simp only [↓reduceIte] at grown
          simp only [grown.1,List.length_append,List.length_singleton]
          omega
      · exact returns rfl ⟨⟨good,by dsimp only; omega⟩,rfl⟩
    · rintro ⟨u,j⟩ ⟨⟨good,room⟩,same⟩
      cases same
      simp only [uncurry_apply_pair,level,bind_ok]
      exact ih u good room

private theorem inside_loop (q : Ground g s d) {o : Option graph.Instance} (up : Climb s k o)
    {t : scope.Index Unit} (good : Aligned t) :
    ∀ b, «structure».deferred.held_loop1 o g s t b ⦃ _b => True ⦄ := by
  induction up with
  | top k =>
    intro b
    rw [«structure».deferred.held_loop1.eq_def]
    exact returns rfl trivial
  | @up k i l read rest ih =>
    intro b
    have inside := Climb.inside q (.up read rest)
    rw [«structure».deferred.held_loop1.eq_def]
    dsimp only
    refine via _ (truly (index_runs good i 0#usize)) (fun o _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (truly (body_runs q inside)) (fun a _ => ?_)
    split
    · exact returns rfl trivial
    simp only [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact ih true

theorem held_runs (q : Ground g s d) (small : d ≤ 1024) (one : site.val < g.bodies.val.length)
    (two : i.val < g.bodies.val.length) :
    «structure».deferred.held g s site i ⦃ _b => True ⦄ := by
  obtain ⟨t,new,good,none⟩ := Ownership.empty Unit
  unfold «structure».deferred.held
  refine via _ (level_runs q two) (fun l _ => ?_)
  split
  · exact returns rfl trivial
  rw [new,bind_ok]
  refine via _ (around_loop (q.climb site one) t good (by simp [none]; omega)) (fun u ok => ?_)
  exact inside_loop q (q.climb i two) ok false

/-- A place names two stored bodies. -/
def Sits (g : graph.Graph) (x : Place) : Prop :=
  x.body.val < g.bodies.val.length ∧ x.at.val < g.bodies.val.length

theorem signature_runs (q : Ground g s d) (small : d ≤ 1024)
    (one : site.val < g.bodies.val.length) (at_ : Sits g x) :
    «structure».deferred.signature g s site x ⦃ _b => True ⦄ := by
  unfold «structure».deferred.signature
  refine via _ (truly (body_runs q at_.1)) (fun a _ => ?_)
  refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
  split
  · exact returns rfl trivial
  refine via _ (level_runs q at_.1) (fun l _ => ?_)
  split
  · refine via _ (held_runs q small one at_.2) (fun _ _ => returns rfl trivial)
  · choices

theorem unbraced_runs (links : Edges g) (low : i.val < g.bodies.val.length) :
    «structure».unbraced g i
      ⦃ b => b = true → ∀ a, g.bodies.val[i.val]? = some a → a.properties.val = [] ⦄ := by
  have read := List.getElem?_eq_getElem low
  unfold «structure».unbraced
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  split
  · exact returns rfl (by simp)
  dsimp only
  split
  case isFalse => exact returns rfl (by simp)
  refine via (fun b => b = true → (g.bodies.val[i.val]).properties.val = []) ?_ (fun b ok => ?_)
  · refine returns rfl fun empty => ?_
    simpa [alloc.vec.Vec.is_empty,alloc.vec.Vec.length] using empty
  split
  · next yes =>
    obtain ⟨_,v,_,opens⟩ := items_runs links (List.getElem_mem low)
    rw [opens,bind_ok]
    refine returns rfl fun _ a hit => ?_
    cases Option.some.inj (read.symm.trans hit)
    exact ok yes
  · exact returns rfl (by simp)

end RustM4.Configured.SourceScheduledResolution
