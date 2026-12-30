import Proofs.M4.SourceLoadEvents

/-! A visit can defer a clause, splice a module, or pay for a fresh
scan. Store the outstanding scan and the two completed logs in one
bound. Counting just the present queue would lose all earlier writes. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

structure Booked (price : Nat) (l : Loader) (todo : List Step) : Prop where
  count : l.limits.count.val ≤ 256
  size : l.limits.aggregate.val ≤ 8388608
  requests : l.state.requests.val.length ≤ 256
  space : l.state.deferred.val.length + l.state.splices.val.length +
    (todo.length + spare price l) ≤ Usize.max

variable {price : Nat} {l k b : Loader} {g h : graph.Graph} {r : Request}
    {units ids : List graph.Unit} {x : Step} {todo tasks : List Step}
    {item : SourceImage.Resource} {u : graph.Unit} {s : modules.source.Source}
    {n out : reports.Reports}

theorem Booked.start {table names cfg} (built : Resources.Built g cfg table l names)
    (credit : Reserve price l h todo) : Booked price l todo := by
  refine ⟨built.amount.trans_le (Nat.min_le_right _ _),
    built.size.trans_le (Nat.min_le_right _ _),by rw [built.requests]; decide,?_⟩
  rw [built.waiting,built.splices]
  simpa using credit.stack

theorem Booked.limits (p : Booked price l todo) {rs cap profile base}
    (files : Files rs cap profile base l.state g units) :
    l.limits.aggregate.val < Usize.max ∧ l.state.sources.val.length < Usize.max := by
  have platform := RustM3.Driver.platform
  have len := files.requests.length_le
  rw [List.length_map] at len
  have size := p.size
  have req := p.requests
  omega

theorem Booked.room (p : Booked price l (x :: todo)) :
    l.state.deferred.val.length < Usize.max ∧ l.state.splices.val.length < Usize.max := by
  have bound := p.space
  rw [List.length_cons] at bound
  omega

theorem Booked.parent {owner : graph.Unit} (p : Booked price l (x :: todo))
    (logs : ExactImports l.state)
    (rooted : owner ≠ 0#usize → ∃ t, Recorded l.state owner t) : ParentRoom l.state owner := by
  by_cases root : owner = 0#usize
  · exact .inl root
  obtain ⟨t,record⟩ := rooted root
  refine .inr ⟨t,record,?_⟩
  rw [logs _ _ record]
  exact lt_of_le_of_lt (List.length_filterMap_le _ _) p.room.2

private theorem requested (p : Booked price l (x :: todo))
    (step : Fetch l g n r item units todo k h out ids tasks) :
    k.state.requests.val.length ≤ 256 := by
  cases step with
  | depth | count | nested => exact p.requests
  | @request _ _ _ _ _ _ v _ room _ log answer =>
    have len : v.val.length ≤ 256 := by
      rw [log,List.length_append,List.length_singleton]
      exact Nat.le_trans room p.count
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact len
    | source source =>
      cases source with
      | length | aggregate | invalid | deep => exact len
      | entered _ _ _ _ _ _ _ _ eq => rw [eq]; exact len

theorem Booked.fetch (p : Booked price l (x :: todo))
    (before : Reserve price l g (x :: todo)) (rate : Rate price) (cost : ScanRate price)
    (ranges : ChildrenOf l g r item) (step : Fetch l g n r item units todo k h out ids tasks) :
    Booked price k tasks := by
  obtain ⟨_,_,log,_,limits,_,deferred,_⟩ := fetch_fields step
  refine ⟨by rw [limits]; exact p.count,by rw [limits]; exact p.size,requested p step,?_⟩
  rw [deferred,log]
  exact (Nat.add_le_add_left (before.task_bound rate cost ranges step) _).trans p.space

theorem Booked.spend (p : Booked price l (x :: todo)) (limits : k.limits = l.limits)
    (req : k.state.requests = l.state.requests)
    (paid : l.state.aggregate.val ≤ k.state.aggregate.val)
    (writes : k.state.deferred.val.length + k.state.splices.val.length ≤
      l.state.deferred.val.length + l.state.splices.val.length + 1) :
    Booked price k todo := by
  refine ⟨by rw [limits]; exact p.count,by rw [limits]; exact p.size,
    by rw [req]; exact p.requests,?_⟩
  have bound := p.space
  rw [List.length_cons] at bound
  have := spare_after_charge price limits req paid
  omega

theorem Booked.close {prior errors} (p : Booked price l (.Complete r u prior :: todo))
    (receipt : Receipt (cleared l r) b r u false) (step : Publication b r u s errors prior k) :
    Booked price k todo := by
  obtain ⟨spl,rfl,log⟩ := receipt
  have len : spl.val.length = l.state.splices.val.length + 1 := by
    rw [log,List.length_append,List.length_singleton]
    rfl
  have room : l.state.deferred.val.length + spl.val.length ≤
      l.state.deferred.val.length + l.state.splices.val.length + 1 := by omega
  cases step with
  | failed => exact p.spend rfl rfl le_rfl room
  | saved _ _ edge =>
    generalize r.context.owner = owner at edge
    cases edge <;> exact p.spend rfl rfl le_rfl room

theorem Booked.reuse {id : graph.Instance} (p : Booked price l (x :: todo))
    (step : Reuse l g n r u s id k h out) : Booked price k todo := by
  cases step with
  | over => exact p.spend rfl rfl le_rfl (Nat.le_succ _)
  | paid _ cost receipt _ edge =>
    obtain ⟨spl,rfl,log⟩ := receipt
    have len : spl.val.length = l.state.splices.val.length + 1 := by
      rw [log,List.length_append,List.length_singleton]
      rfl
    have room : l.state.deferred.val.length + spl.val.length ≤
        l.state.deferred.val.length + l.state.splices.val.length + 1 := by omega
    have paid := (Nat.le_add_right l.state.aggregate.val s.weight.val).trans_eq cost.symm
    generalize r.context.owner = owner at edge
    cases edge <;> exact p.spend rfl rfl paid room

end RustM4.SourceAdmission.SourceBranches
