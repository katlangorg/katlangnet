import Proofs.M4.SourceScheduledResolutionArrange
import Proofs.M4.SourceReachedSettlementFinish

/-! Order the inputs of every body and publish them. A body keeps at most two
names for each of its recorded expressions, so the table of inferred names has
room for all of them. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceReachedSettlement (total)
open katlang_kernel.«structure».inputs (Votes)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {i : graph.Instance} {n : graph.Node} {p : prelude.Prelude}

/-- The marks above every possible reading order fit into the two counters. -/
def Fitting (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∃ left right : graph.Node → Nat, (∀ n, Marked g s n (left n) (right n)) ∧
    ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l → ∀ us,
      Listing g l.occurrences.val us →
        (us.map left).sum ≤ Usize.max ∧ (us.map right).sum ≤ Usize.max

/-- The facts between two ordered bodies. -/
structure Ordered (g : graph.Graph) (s : scope.Scopes) (p : prelude.Prelude)
    (f : «structure».Facts) : Prop where
  held : Held g f
  native : f.prelude = p
  wide : ∀ (i : graph.Instance) x, f.summaries.val[i.val]? = some x →
    x.inputs.val.length ≤ 2*span s i

theorem edit_known (h : Held g f) (low : i.val < g.bodies.val.length) :
    ∃ x, f.summaries.val[i.val]? = some x ∧ Summed g x ∧ «structure».Facts.edit f i =
      .ok (x,fun y => {f with summaries := RustM3.write f.summaries i y}) := by
  have read := List.getElem?_eq_getElem (h.summaries ▸ low : i.val < f.summaries.val.length)
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  exact ⟨_,read,h.summed _ (List.mem_of_getElem? read),
    by simp [«structure».Facts.edit,lift,alloc.vec.Vec.deref_mut,write,read]; rfl⟩

private theorem at_known (h : Held g f) (low : Written g n) :
    ∃ x, Refers g x ∧ «structure».Facts.at f n =
      .ok (x,fun y => {f with references := RustM3.write f.references n y}) := by
  have read := List.getElem?_eq_getElem (h.references ▸ low.low : n.val < f.references.val.length)
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».Reference)
      f.references.slice n = .ok (f.references.val[n.val]?,f.references.slice.set_opt n) :=
    RustM3.update _ _
  exact ⟨_,h.refers _ (List.mem_of_getElem? read),
    by simp [«structure».Facts.at,lift,alloc.vec.Vec.deref_mut,write,read]; rfl⟩

private theorem Ordered.write (h : Ordered g s p f) {y : «structure».Summary} (ok : Summed g y)
    (few : y.inputs.val.length ≤ 2*span s i) :
    Ordered g s p {f with summaries := RustM3.write f.summaries i y} := by
  refine ⟨h.held.summary ok,h.native,fun j x hit => ?_⟩
  simp only [RustM3.write_val,List.getElem?_set] at hit
  split at hit
  · next same =>
    obtain rfl : i = j := UScalar.eq_of_val_eq same
    split at hit
    · cases hit
      exact few
    · cases hit
  · exact h.wide j x hit

theorem declaration_runs (q : Ground g s d) (deep : Deep g s) {v : «structure».Namespace}
    (spaced : Spaced g v) : «structure».order.Facts.declaration f s v
      ⦃ o => ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  unfold «structure».order.Facts.declaration
  cases v <;> try exact returns rfl (by simp)
  dsimp only
  refine via _ (level_runs q spaced) (fun l ok => ?_)
  cases enter : l.ingress with
  | none => exact returns rfl (by simp)
  | some x =>
    cases x
    case Member m =>
      refine returns rfl fun m hit => ?_
      cases hit
      exact deep.entrances l (List.mem_of_getElem? ok.1) _ enter
    all_goals exact returns rfl (by simp)

theorem spreading_runs (q : Ground g s d) (deep : Deep g s) (h : Held g f) (w : Whole g n) :
    «structure».order.Facts.spreading f g s n ⦃ _o => True ⦄ := by
  unfold «structure».order.Facts.spreading
  refine via _ (expr_runs w.written) (fun e ok => ?_)
  obtain ⟨read,_⟩ := ok
  cases term : e.term
  case Dot m k x o c =>
    dsimp only
    refine via _ (truly (site_reads s n)) (fun o _ => ?_)
    refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
    split
    case isFalse => exact returns rfl trivial
    refine via _ (truly (reference_runs h w.written)) (fun r _ => ?_)
    refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
    split
    case isFalse => exact returns rfl trivial
    refine via _ (structure_runs q h (w.receiver read term).1) (fun v spaced => ?_)
    refine via _ (declaration_runs q deep spaced) (fun o ok => ?_)
    cases o with
    | none => exact returns rfl trivial
    | some m =>
      dsimp only
      refine via _ (truly (property_runs q (ok m rfl))) (fun _ _ => ?_)
      split <;> exact returns rfl trivial
  all_goals exact returns rfl trivial

private theorem order_loop (q : Ground g s d) (deep : Deep g s) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (f : «structure».Facts), Rest it xs →
      (∀ n ∈ xs, Whole g n) → Ordered g s p f →
      «structure».order.Facts.order_loop it f g s ⦃ u => Ordered g s p u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it f pending _ h
    rw [«structure».order.Facts.order_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl h
  | cons n ns ih =>
    intro it f pending whole h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have here := whole n List.mem_cons_self
    have go := fun u ok => ih next u later (fun x hit => whole x (List.mem_cons_of_mem _ hit)) ok
    rw [«structure».order.Facts.order_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (spreading_runs q deep h.held here) (fun o _ => ?_)
    cases o with
    | none => exact go f h
    | some m =>
      obtain ⟨r,refs,at_⟩ := at_known h.held here.written
      dsimp only
      rw [at_,bind_ok]
      simp only [uncurry_apply_pair]
      exact go _ ⟨h.held.reference {refs with},h.native,h.wide⟩

/-- The chosen inputs of one body in their new order. -/
private theorem reorder_inputs_runs (q : Ground g s d) (deep : Deep g s) (fit : Fitting g s)
    (h : Ordered g s p f) (listed : i ∈ s.order.val) (room : 2*span s i ≤ Usize.max)
    {x : «structure».Summary} (read : f.summaries.val[i.val]? = some x) {l : scope.Level}
    (level : s.levels.val[i.val]? = some l)
    (list : Listing g l.occurrences.val x.detected.val) :
    «structure».inputs.Facts.reorder_inputs f g s i ⦃ u => Ordered g s p u ⦄ := by
  obtain ⟨left,right,marks,small⟩ := fit
  have low := q.listed i listed
  have size : span s i = l.occurrences.val.length := by simp only [span,level]
  unfold «structure».inputs.Facts.reorder_inputs
  refine via _ (summary_runs h.held low) (fun y ok => ?_)
  obtain ⟨again,_⟩ := ok
  cases Option.some.inj (read.symm.trans again)
  refine via _ (tally_runs q h.held i marks x.detected (fun n hit => (list.whole n hit).written)
    (small i listed l level _ list).1 (small i listed l level _ list).2) (fun v ok => ?_)
  obtain ⟨a,b,tally,placed⟩ := ok
  refine via _ (movable_runs q h.held low) (fun certain _ => ?_)
  refine via (fun r => r.1 = f) ?_ (fun ⟨f',certain'⟩ same => ?_)
  · split
    · refine via (fun _ : Bool => True) ?_ (fun b _ => returns rfl rfl)
      split
      · refine via _ (arranged_runs q deep h.held low room true) (fun us ok => ?_)
        obtain ⟨l',level',list'⟩ := ok
        cases Option.some.inj (level.symm.trans level')
        refine via _ (tally_runs q h.held i marks us (fun n hit => (list'.whole n hit).written)
          (small i listed l level _ list').1 (small i listed l level _ list').2) (fun w ok => ?_)
        obtain ⟨a',b',other,_⟩ := ok
        exact agrees_runs tally other
      · exact returns rfl trivial
    · exact returns rfl rfl
  obtain rfl : f' = f := same
  simp only [uncurry_apply_pair]
  refine via (fun u => Tally g u x.detected.val.length a b) ?_ (fun u ok => ?_)
  · split
    · exact reorder_runs tally placed
    · exact returns rfl tally
  refine via _ (chosen_runs ok) (fun ys ok => ?_)
  obtain ⟨y,_,sums,edit⟩ := edit_known h.held low
  rw [edit,bind_ok]
  simp only [uncurry_apply_pair]
  exact returns rfl (h.write {sums with inputs := ok.1} (ok.2.trans (by
    have := list.few
    omega)))

theorem ordered_body (q : Ground g s d) (deep : Deep g s) (fit : Fitting g s)
    (h : Ordered g s p f) (listed : i ∈ s.order.val) (room : 2*span s i ≤ Usize.max) :
    «structure».order.Facts.order f g s i ⦃ u => Ordered g s p u ⦄ := by
  have low := q.listed i listed
  unfold «structure».order.Facts.order
  refine via _ (level_runs q low) (fun l ok => ?_)
  obtain ⟨level,_⟩ := ok
  refine via _ (iter_runs l.occurrences) (fun it pending => ?_)
  refine via _ (order_loop q deep _ it f pending (deep.uses l (List.mem_of_getElem? level)) h)
    (fun u next => ?_)
  refine via _ (arranged_runs q deep next.held low room false) (fun us ok => ?_)
  obtain ⟨l',level',list⟩ := ok
  cases Option.some.inj (level.symm.trans level')
  obtain ⟨y,read,sums,edit⟩ := edit_known next.held low
  rw [edit,bind_ok]
  simp only [uncurry_apply_pair]
  have done : Ordered g s p {u with summaries := RustM3.write u.summaries i {y with detected := us}} :=
    next.write {sums with} (next.wide i y read)
  have known : (RustM3.write u.summaries i {y with detected := us}).val[i.val]? =
      some {y with detected := us} := by
    have : i.val < u.summaries.val.length := next.held.summaries ▸ low
    simp [RustM3.write_val,this]
  refine via _ (summary_runs done.held low) (fun z ok => ?_)
  split
  · exact reorder_inputs_runs q deep fit done listed room known level list
  · exact returns rfl done

/-- One flag of the facts records whether any member has a marker. -/
private theorem flagged (h : Ordered g s p f) (b : Bool) :
    Ordered g s p {f with spreads := b} := ⟨{h.held with},h.native,h.wide⟩

private theorem spread_loop (q : Ground g s d) (deep : Deep g s) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts), Rest it xs →
      (∀ i ∈ xs, i.val < g.bodies.val.length) → Ordered g s p f →
      «structure».order.Facts.order_inputs_loop0 it f g ⦃ u => Ordered g s p u ⦄ := by
  have inner : ∀ (xs : List graph.Member) (it : Iter graph.Member) (f : «structure».Facts),
      Rest it xs → (∀ m ∈ xs, m.val < g.members.val.length) → Ordered g s p f →
      «structure».order.Facts.order_inputs_loop0_loop0 it f g ⦃ u => Ordered g s p u ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it f pending _ h
      rw [«structure».order.Facts.order_inputs_loop0_loop0.eq_def,exhausted pending,bind_ok]
      exact returns rfl h
    | cons m ms ih =>
      intro it f pending low h
      obtain ⟨next,get,later⟩ := RustM2.more pending
      have go := fun u ok => ih next u later (fun x hit => low x (List.mem_cons_of_mem _ hit)) ok
      rw [«structure».order.Facts.order_inputs_loop0_loop0.eq_def,get,bind_ok]
      simp only [uncurry_apply_pair]
      refine via _ (truly (property_runs q (low m List.mem_cons_self))) (fun _ _ => ?_)
      split
      · exact go _ (flagged h true)
      · exact go _ h
  intro xs
  induction xs with
  | nil =>
    intro it f pending _ h
    rw [«structure».order.Facts.order_inputs_loop0.eq_def,exhausted pending,bind_ok]
    exact returns rfl h
  | cons i xs ih =>
    intro it f pending low h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [«structure».order.Facts.order_inputs_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (body_runs q (low i List.mem_cons_self)) (fun a ok => ?_)
    refine via _ (iter_runs a.properties) (fun it2 rest => ?_)
    refine via _ (inner _ it2 f rest (deep.properties a (List.mem_of_getElem? ok.1)) h)
      (fun u ok => ?_)
    exact ih next u later (fun x hit => low x (List.mem_cons_of_mem _ hit)) ok

private theorem bodies_loop (q : Ground g s d) (deep : Deep g s) (fit : Fitting g s)
    (room : ∀ i ∈ s.order.val, 2*span s i ≤ Usize.max) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts), Rest it xs →
      (∀ i ∈ xs, i ∈ s.order.val) → Ordered g s p f →
      «structure».order.Facts.order_inputs_loop1 it f g s.levels s.order s.earlier s.start
        s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
        s.module_reads ⦃ u => Ordered g s p u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it f pending _ h
    rw [«structure».order.Facts.order_inputs_loop1.eq_def,exhausted pending,bind_ok]
    exact returns rfl h
  | cons i xs ih =>
    intro it f pending inside h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have listed := inside i List.mem_cons_self
    obtain ⟨u,run,ok⟩ := finishes (ordered_body q deep fit h listed (room i listed))
    rw [«structure».order.Facts.order_inputs_loop1.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    change WP.spec (Aeneas.Std.bind («structure».order.Facts.order f g s i) _) _
    rw [run,bind_ok]
    exact ih next u later (fun j hit => inside j (List.mem_cons_of_mem _ hit)) ok

/-- Promote the inputs of one body. -/
private theorem publish_runs (h : Ordered g s p f) (low : i.val < g.bodies.val.length) {k : Nat}
    {t : scope.Scopes} (noted : Noted s t k)
    (room : s.inferred.entries.val.length + k + 2*span s i ≤ Usize.max) :
    «structure».inputs.Facts.publish_inputs f g t i ⦃ u => Noted s u (k + 2*span s i) ⦄ := by
  have size := noted.chosen
  have other := noted.refused
  unfold «structure».inputs.Facts.publish_inputs
  refine via _ (summary_runs h.held low) (fun y ok => ?_)
  obtain ⟨read,sums⟩ := ok
  have few := h.wide i y read
  refine via _ (iter_runs y.inputs) (fun it rest => ?_)
  obtain ⟨u,run,t',eq,good,grown⟩ := finishes (publish_loop (g := g) (i := i) _ it t rest
    sums.inputs noted.inferred (by omega))
  refine returns run ?_
  subst eq
  refine ⟨?_,good,noted.excluded,by dsimp only; omega,by dsimp only; omega⟩
  conv_lhs => rw [noted.same]

private theorem publish_all (q : Ground g s d) (h : Ordered g s p f) :
    ∀ (r : Nat) (t : scope.Scopes) (i : Usize) (k : Nat), s.order.val.length ≤ i.val + r →
      Noted s t k →
      s.inferred.entries.val.length + k + 2*total s (s.order.val.drop i.val) ≤ Usize.max →
      «structure».order.Facts.order_inputs_loop2 f g t i ⦃ fun o => ∃ u k, Noted s u k ∧
        o = (u.levels,u.order,u.earlier,u.start,u.regions,u.unused,u.sites,u.properties,
          u.captures,u.inferred,u.excluded,u.indexed,u.module_reads) ⦄ := by
  intro r
  induction r with
  | zero =>
    intro t i k done noted _
    have order : t.order = s.order := by rw [noted.same]
    rw [«structure».order.Facts.order_inputs_loop2.eq_def]
    simp only [fetch,deref_val,bind_ok]
    rw [order,List.getElem?_eq_none (by omega)]
    exact returns rfl ⟨t,k,noted,by rw [← order]⟩
  | succ r ih =>
    intro t i k size noted room
    have order : t.order = s.order := by rw [noted.same]
    rw [«structure».order.Facts.order_inputs_loop2.eq_def]
    simp only [fetch,deref_val,bind_ok]
    rw [order]
    cases get : s.order.val[i.val]? with
    | none => exact returns rfl ⟨t,k,noted,by rw [← order]⟩
    | some a =>
      obtain ⟨wide,here⟩ := List.getElem?_eq_some_iff.mp get
      have small : s.order.val.length ≤ Usize.max := s.order.property
      rw [List.drop_eq_getElem_cons wide,here] at room
      simp only [SourceReachedSettlement.total,List.map_cons,List.sum_cons] at room
      dsimp only
      refine via _ (publish_runs h (q.listed a (List.mem_of_getElem? get)) noted (by omega))
        (fun u next => ?_)
      refine via _ (add_runs _ _) (fun j eq => ?_)
      have eq : j.val = i.val + 1 := by
        rw [eq,Structural.saturated,show (1#usize : Usize).val = 1 from rfl]
        omega
      exact ih u j _ (by omega) next (by rw [eq]; unfold SourceReachedSettlement.total; omega)

/-- The inputs of all bodies get their order, and only the table of inferred
names of the scopes changes. -/
theorem order_inputs_runs (q : Ground g s d) (deep : Deep g s) (fit : Fitting g s)
    (room : ∀ i ∈ s.order.val, 2*span s i ≤ Usize.max) (h : Ordered g s p f)
    (space : s.inferred.entries.val.length + 2*total s s.order.val ≤ Usize.max) :
    ∃ t u k, «structure».order.Facts.order_inputs f g s = .ok (t,u) ∧ Ordered g s p t ∧
      Noted s u k := by
  have run : «structure».order.Facts.order_inputs f g s ⦃ fun o => Ordered g s p o.1 ∧
      ∃ k, Noted s o.2 k ⦄ := by
    unfold «structure».order.Facts.order_inputs
    refine via _ (iter_runs s.order) (fun it pending => ?_)
    refine via _ (spread_loop q deep _ it f pending q.listed h) (fun t h => ?_)
    refine via _ (iter_runs s.order) (fun it pending => ?_)
    refine via _ (bodies_loop q deep fit room _ it t pending (fun _ hit => hit) h) (fun t h => ?_)
    refine via _ (publish_all q h _ s 0#usize 0 (Nat.le_add_left _ _) (.start q 0)
      (by simpa using space)) (fun o ok => ?_)
    obtain ⟨u,k,noted,rfl⟩ := ok
    exact returns rfl ⟨h,k,noted⟩
  obtain ⟨⟨t,u⟩,call,ok,k,noted⟩ := finishes run
  exact ⟨t,u,k,call,ok,noted⟩

end RustM4.Configured.SourceScheduledResolution
