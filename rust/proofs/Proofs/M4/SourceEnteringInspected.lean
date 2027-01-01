import Proofs.M4.SourceEnteringReserve
import Proofs.M4.FlagInspection
import Proofs.M4.FlagWork

/-! After a run of the builder the scopes are inspected once more, because an accepted program
with a waiting clause has a region. The inspection reads only the bodies of this operation, so
it returns from every state that a run with enough room can reach. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership FixedMiss

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes} {x : scope.Task} {ts : Jobs}

private theorem fees_same {α} {cost : α → Nat} {xs ys : List α} {ids : List graph.Instance}
    (same : ∀ i ∈ ids, (ys[i.val]?.map cost).getD 0 = (xs[i.val]?.map cost).getD 0) :
    fees cost ys ids = fees cost xs ids := by
  unfold fees Ownership.total
  rw [List.map_map,List.map_map]
  congr 1
  exact List.map_congr_left same

private theorem fees_last {α} (cost : α → Nat) (xs : List α) (ids : List graph.Instance)
    (i : graph.Instance) :
    fees cost xs (ids ++ [i]) = fees cost xs ids + (xs[i.val]?.map cost).getD 0 := by
  simp [fees,Ownership.total]

private theorem fees_bump {α} {cost : α → Nat} {xs : List α} {k : Nat} {a b : α}
    (read : xs[k]? = some a) (more : cost b = cost a + 1) :
    ∀ ids : List graph.Instance, ids.Nodup → fees cost (xs.set k b) ids ≤ fees cost xs ids + 1
  | [], _ => by simp [fees,Ownership.total]
  | i :: rest, once => by
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have split (ys : List α) : fees cost ys (i :: rest) =
        (ys[i.val]?.map cost).getD 0 + fees cost ys rest := by
      simp [fees,Ownership.total]
    rw [split,split]
    by_cases eq : k = i.val
    · subst eq
      rw [fees_same (xs := xs) (ys := xs.set i.val b) (ids := rest) (by
        intro j mem
        have ne : i.val ≠ j.val := fun h => fresh (UScalar.eq_of_val_eq h ▸ mem)
        rw [List.getElem?_set_ne ne])]
      rw [List.getElem?_set_self low,read]
      simp only [Option.map_some,Option.getD_some]
      omega
    rw [List.getElem?_set_ne eq]
    have := fees_bump read more rest once
    omega

/-- What the inspection reads of the bodies that the current operation has entered. -/
structure Scanned (g : graph.Graph) (s : scope.Scopes) (ts : Jobs) : Prop where
  once : s.order.val.Nodup
  entered : ∀ i ∈ s.order.val, i.val < g.bodies.val.length ∧ hasParent s i
  empty : ∀ l ∈ s.levels.val, l.ingress = none → l.occurrences.val = []
  above : ∀ i j : graph.Instance, outgoing s.levels.val i = some j → hasParent s j
  uses : fees occurrences s.levels.val s.order.val + Ownership.total Ownership.absent s.sites.val ≤
    g.nodes.val.length
  paid : fees (bodyCost g) g.bodies.val s.order.val +
    vacancy (feeAt g (bodyCost g)) s.levels.val ≤ Usize.max
  routes : Routes g s
  tasks : ∀ x ∈ ts, PendingRoute g x
  flags : FlagOrder g s s.order.val

private theorem scheduled (scan : Scanned g s ts) {e : scope.Entry} {a : graph.Algorithm}
    {l outer : scope.Level} {rest jobs : Jobs} (slot : Fresh g s e a l outer rest)
    (placed : hasParent s (lexical p e a)) (known : outer.ingress ≠ none)
    (registered : Enrolled g p s e a l outer t jobs) (route : PendingRoute g (.Enter e))
    (later : ∀ x ∈ jobs ++ rest, PendingRoute g x) : Scanned g t (jobs ++ rest) := by
  obtain ⟨keep,entered⟩ := registered.retains slot
  obtain ⟨v,k,cs,_,_,levels,_⟩ := registered.placed
  have low := (List.getElem?_eq_some_iff.mp slot.level).choose
  have vacant : ¬hasParent s e.body := by
    rintro ⟨_,read,used⟩
    cases Option.some.inj (read.symm.trans slot.level)
    exact used slot.unset
  have fresh : e.body ∉ s.order.val := fun hit => vacant (scan.entered _ hit).2
  have apart : e.body.val ≠ (container s e).val := fun h =>
    slot.separate (UScalar.eq_of_val_eq h)
  have near : t.levels.val[(container s e).val]? = some {outer with children := cs} := by
    rw [levels,List.getElem?_set_self (by
      rw [List.length_set]
      exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)]
  have mine : t.levels.val[e.body.val]? = some (layer l e a p v k s.earlier outer t.order) := by
    rw [levels,List.getElem?_set_ne (Ne.symm apart),List.getElem?_set_self low]
  have far : ∀ i : Nat, i ≠ e.body.val → i ≠ (container s e).val →
      t.levels.val[i]? = s.levels.val[i]? := by
    intro i one two
    rw [levels,List.getElem?_set_ne (Ne.symm two),List.getElem?_set_ne (Ne.symm one)]
  have same : ∀ i : graph.Instance, i ≠ e.body →
      outgoing t.levels.val i = outgoing s.levels.val i := by
    intro i ne
    have one : i.val ≠ e.body.val := fun h => ne (UScalar.eq_of_val_eq h)
    by_cases two : i.val = (container s e).val
    · simp [outgoing,two,near,slot.ancestor]
    simp [outgoing,far i.val one two]
  have len : t.levels.val.length = s.levels.val.length := by simp [levels]
  have spent := vacancy_enrolled (feeAt g (bodyCost g)) slot registered
  have silent := scan.empty l (List.mem_of_getElem? slot.level) slot.unset
  refine ⟨?_,?_,?_,?_,?_,?_,scan.routes.enter route slot registered,later,?_⟩
  · rw [registered.order,List.nodup_append]
    refine ⟨scan.once,by simp,?_⟩
    rintro i hit _ last rfl
    cases List.mem_singleton.mp last
    exact fresh hit
  · intro i hit
    rw [registered.order] at hit
    rcases List.mem_append.mp hit with old | last
    · exact ⟨(scan.entered i old).1,keep.levels i (scan.entered i old).2⟩
    cases List.mem_singleton.mp last
    exact ⟨(List.getElem?_eq_some_iff.mp slot.body).choose,entered⟩
  · intro l' mem free
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact scan.empty l' mem free
      simp [layer] at free
    exact (known free).elim
  · intro i j edge
    by_cases eq : i = e.body
    · subst eq
      have up : lexical p e a = j := by simpa [outgoing,mine,layer] using edge
      exact keep.levels _ (up ▸ placed)
    rw [same i eq] at edge
    exact keep.levels _ (scan.above i j edge)
  · rw [registered.order,registered.sites,fees_last,mine]
    have old : fees occurrences t.levels.val s.order.val = fees occurrences s.levels.val s.order.val := by
      apply fees_same
      intro i hit
      have one : i.val ≠ e.body.val := fun h => fresh (UScalar.eq_of_val_eq h ▸ hit)
      by_cases two : i.val = (container s e).val
      · rw [two,near,slot.ancestor]
        rfl
      rw [far i.val one two]
    have none : occurrences (layer l e a p v k s.earlier outer t.order) = 0 := by
      change l.occurrences.val.length = 0
      rw [silent]
      rfl
    rw [old]
    simp only [Option.map_some,Option.getD_some,none]
    exact scan.uses
  · rw [registered.order,fees_last]
    have := scan.paid
    unfold feeAt at spent this ⊢
    omega
  rw [registered.order]
  refine (scan.flags.transfer len fun i hit => same i fun h => fresh (h ▸ hit)).append ?_ fresh ?_
  · refine .cons mine slot.body (by simp) ?_ .nil
    intro j hit
    cases Option.some.inj (hit : some (lexical p e a) = some j)
    have ne : lexical p e a ≠ e.body := fun h => vacant (h ▸ placed)
    obtain ⟨_,read,_⟩ := placed
    exact ⟨by simpa using ne,by rw [len]; exact (List.getElem?_eq_some_iff.mp read).choose⟩
  intro i hit edge
  rw [same i fun h => fresh (h ▸ hit)] at edge
  exact vacant (scan.above i _ edge)

/-- Each step of the builder keeps what the inspection reads. -/
theorem Scanned.after {ys} (listed : SourceImage.PropertyOwners.Listed g)
    (scan : Scanned g s (x::ts)) (work : LocatedWork g p s (x::ts)) (step : Event g p s ts x t ys) :
    Scanned g t ys := by
  have current := scan.tasks x List.mem_cons_self
  have later : ∀ y ∈ ts, PendingRoute g y := fun y hit => scan.tasks y (List.mem_cons_of_mem _ hit)
  cases step with
  | shared | present | last => exact {scan with tasks := later}
  | child =>
    refine {scan with tasks := ?_}
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact trivial
    rcases List.mem_cons.mp hit with rfl | hit
    · exact trivial
    exact later y hit
  | @openLevel e a l outer t jobs slot placed registered =>
    obtain ⟨_,read,known⟩ := (work.2 _ List.mem_cons_self).container_alive
    cases Option.some.inj (read.symm.trans slot.ancestor)
    obtain ⟨_,_,_,_,_,_,_,picked⟩ := registered.placed
    refine scheduled scan slot placed known registered current ?_
    intro y hit
    exact (List.mem_append.mp hit).elim (scheduled_routes listed slot.body picked y) (later y)
  | @occurrence n e l r t next read vacant here bound record =>
    obtain ⟨v,added,levels⟩ := record.levels
    have keep := record.retains vacant here
    obtain ⟨_,at_,known⟩ := (work.2 _ List.mem_cons_self).2
    cases Option.some.inj (at_.symm.trans here)
    have consumed := change_total Ownership.absent vacant (some r)
    simp only [Ownership.absent,Option.isNone_none,Option.isNone_some,↓reduceIte,
      Bool.false_eq_true] at consumed
    rw [← record.sites] at consumed
    refine ⟨by rw [record.order]; exact scan.once,?_,?_,?_,?_,
      by rw [record.order,vacancy_attached _ here record]; exact scan.paid,
      scan.routes.attach read here record,?_,scan.flags.attach here record⟩
    · intro i hit
      rw [record.order] at hit
      exact ⟨(scan.entered i hit).1,keep.levels i (scan.entered i hit).2⟩
    · intro l' mem free
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact scan.empty l' mem free
      exact (known free).elim
    · intro i j edge
      rw [levels,parent_unchanged (b := {l with occurrences := v}) here rfl] at edge
      exact keep.levels _ (scan.above i j edge)
    · rw [record.order,levels]
      have := fees_bump (cost := occurrences) (b := {l with occurrences := v}) here (by
        change v.val.length = l.occurrences.val.length + 1
        rw [added,List.length_append]
        rfl) s.order.val scan.once
      have := scan.uses
      omega
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact continued_route bound
    exact later y hit

/-- The inspection returns and keeps everything except its own marks. -/
theorem Scanned.inspect (scan : Scanned g s []) (links : Edges g)
    (safe : Configured.Absent.Readable g) (few : 2 * g.nodes.val.length ≤ Usize.max)
    (small : g.bodies.val.length + g.nodes.val.length ≤ Usize.max) (d : graph.Name) :
    ∃ v, scope.deferred.Scopes.inspect s g d = .ok v ∧ Deferred.Preserved s v := by
  have uses := scan.uses
  have paid := scan.paid
  have le : g.nodes.val.length ≤ Usize.max := g.nodes.property
  obtain ⟨start,fresh,ok⟩ := fresh_clause
  obtain ⟨v,c,run,enough⟩ := ok.levels (j := 0#usize) links safe scan.routes d (by simp)
    (fun i hit => (scan.entered i hit).1) (by omega) (by omega)
  have seed : Seeded c g.nodes.val.length Usize.max := enough.more (by omega) (by omega)
  have kept : Deferred.Preserved s {s with unused := v} := (Deferred.Preserved.refl s).aux rfl
  have routes := scan.routes.unused v
  obtain ⟨_,q⟩ := queue_start seed
  obtain ⟨u,work⟩ := propagate routes q routes.unmarked few (by omega) rfl
  have previous := Deferred.Tables.work s g _ c kept u work
  obtain ⟨w,flags,_,_⟩ := fixed_lists (j := 0#usize) (by simp) (scan.flags.kept previous)
  have made : scope.deferred.Scopes.inspect s g d = .ok w := by
    rw [scope.deferred.Scopes.inspect,fresh,bind_ok,run]
    simp only [seeded,bind_ok,uncurry_apply_pair,work,flags,output]
  exact ⟨w,made,Deferred.Tables.inspect s g d (.refl _) _ made⟩

end RustM4.Configured.SourceEntering
