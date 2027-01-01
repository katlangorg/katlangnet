import Proofs.M4.GainDrain

/-! Connect the extracted solver to the ambiguity decision for
a bare name or the lexical fallback of a participating dot edge. -/

namespace RustM4.Propagation

open Aeneas.Std katlang_kernel «structure» gain RustM2

variable {g : Net} {e : Evidence} {ps cs todo : List Usize} {k i : Usize}

def expand (e : Evidence) (u : Uses) :=
  (e.absent,e.bound,e.rows,e.supplied,e.claims,e.reasons,e.todo,e.ready,u)

/-- The dependency conclusion is usable only on a complete search. -/
def confirmed (v : Uses) (fixed : Bool) : Bool :=
  if fixed then core.option.Option.is_none v.meter.failure else false

theorem confirmed_iff (v : Uses) (fixed : Bool) :
    confirmed v fixed = true ↔ fixed = true ∧ v.meter.failure = none := by
  cases fixed <;> simp [confirmed,core.option.Option.is_none]

/-- Initial refusal never visits a root or advances either worklist. -/
theorem refused {arena : graph.Graph} {s : scope.Scopes} {f : Facts}
    {us : Uses} {m : budget.Meter} {behind : Bool} {needs : Slice Check}
    (start : Evidence)
    (off : budget.Meter.allocate us.meter (Slice.len needs) = .ok (false,m)) :
    start.settle arena s f us behind needs = .ok (false,start,{us with meter := m}) := by
  rw [Evidence.settle,off,bind_ok,uncurry_apply_pair,ite_eq_right Bool.false_ne_true]

/-- The two preceding stages construct the roots and evidence. The
least closure still characterizes every root when building the graph
exhausts the meter. In that case the returned Boolean is always false. -/
theorem settle {arena : graph.Graph} {s : scope.Scopes} {f : Facts}
    {us vs : Uses} {m : budget.Meter} {behind : Bool}
    {needs : Slice Check} {first : Evidence} {roots : alloc.vec.Vec Usize} (start : Evidence)
    (paid : budget.Meter.allocate us.meter (Slice.len needs) = .ok (true,m))
    (ask : Evidence.settle_loop0 ⟨needs,0⟩ start (alloc.vec.Vec.new Usize) = .ok (first,roots))
    (build : Evidence.settle_loop1 first arena s f {us with meter := m} behind =
      .ok (expand e vs))
    (ready : Presented g e ps cs) (valid : ∀ j ∈ roots.val, g.node j) :
    ∃ fixed z, Evidence.settle start arena s f us behind needs =
        .ok (confirmed vs fixed,z,vs) ∧ Keeps e z ∧
      (fixed = true ↔ ∀ j ∈ roots.val, Follows g j) := by
  obtain ⟨z,prop,keep,_,least⟩ := closure ready
  have fromStart := rest_start (alloc.vec.Vec.deref roots)
  rw [deref_val] at fromStart
  obtain ⟨fixed,last,eq⟩ := FixedMiss.all_roots z fromStart true
  refine ⟨fixed,z,?_,keep,?_⟩
  · have iter : core.slice.Slice.iter needs = .ok ⟨needs,0⟩ := rfl
    have read : core.slice.Slice.iter (alloc.vec.Vec.deref roots) = .ok ⟨alloc.vec.Vec.deref roots,0⟩ := rfl
    simp only [Evidence.settle,paid,iter,ask,bind_ok,uncurry_apply_pair,
      ↓reduceIte,build,expand,prop,read,last]
    cases fixed <;> rfl
  · rw [eq]
    exact ⟨fun h j mem => (least j (valid j mem)).mp (h.2 j mem),
      fun h => ⟨rfl,fun j mem => (least j (valid j mem)).mpr (h j mem)⟩⟩

open reports.detection RustM4.FixedMiss

/-- On the nonempty residual-owner branch of a two-provider lookup,
for a participating bare read or fallback, the report site consults
the least closure of the reason graph and its failure flag. The claim is conditional
on the lookup facts, construction calls and storage. It never assumes
an answer from propagation, settlement, or the reporting function. -/
theorem ambiguity {arena : graph.Graph} {s : scope.Scopes} {f : Facts}
    {key : graph.Name} {ids : List graph.Instance}
    {n : graph.Node} {expr : graph.Expression}
    {occ : scope.Occurrence} {binding : Reference} {provider : graph.Instance}
    {edge : Option graph.Node} {map : overlay.Map} {certain : Bool}
    (stored : arena.nodes.val[n.val]? = some expr) (spelling : expr.term = .Read key)
    (position : s.sites.val[n.val]? = some (some occ))
    (useSite : reports.detection.edge arena s f n = .ok edge)
    (participating : participates map f edge = .ok true)
    (bound : f.references.val[n.val]? = some binding)
    (two : binding.resolution = .Ambiguous provider)
    (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s (some provider) (some occ.owner) true)
    (owners : Asked s f key occ.owner (some provider) ids)
    (nonempty : ids ≠ []) (room : ids.length ≤ Usize.max)
    (miss : deferred.Facts.fixed_miss f arena s occ.owner edge = .ok certain)
    (cache : Gains) (running : cache.uses.meter.failure = none)
    (prior : reports.Reports) :
    ∃ qs : alloc.vec.Vec Check, qs.val = ids.map (fun j => Check.Absent j key) ∧
    ∀ {net : Net} {w : Evidence} {waiting cold : List Usize}
      {newUses : Uses} {m : budget.Meter}
      {first : Evidence} {roots : alloc.vec.Vec Usize},
      budget.Meter.allocate cache.uses.meter (Slice.len (alloc.vec.Vec.deref qs)) = .ok (true,m) →
      Evidence.settle_loop0 ⟨alloc.vec.Vec.deref qs,0⟩ cache.behind (alloc.vec.Vec.new Usize) =
        .ok (first,roots) →
      Evidence.settle_loop1 first arena s f {cache.uses with meter := m} true =
        .ok (expand w newUses) →
      Presented net w waiting cold →
      (∀ j ∈ roots.val, net.node j) →
      ∃ fixed z, (fixed = true ↔ ∀ j ∈ roots.val, Follows net j) ∧ Keeps w z ∧
        let updated := {cache with behind := z, uses := newUses}
        reports.detection.read arena s f map n prior cache =
          if confirmed newUses fixed && certain then (do
            let result ← reports.Reports.error prior .Detection expr.site
              (.Detection (.Ambiguous key provider))
            .ok (result,updated))
          else .ok (prior,updated) := by
  obtain ⟨qs,keys,residualCall⟩ :=
    FixedMiss.residual valid levels owners nonempty room cache running arena
  refine ⟨qs,keys,?_⟩
  intro net w waiting cold newUses m first roots paid ask build data ok
  obtain ⟨fixed,z,call,keep,least⟩ := settle cache.behind paid ask build data ok
  have work : cache.settled arena s f occ.owner key (some provider) =
      .ok (confirmed newUses fixed,{cache with behind := z, uses := newUses}) := by
    simpa [call] using residualCall
  refine ⟨fixed,z,least,keep,?_⟩
  generalize confirmed newUses fixed = answer at work ⊢
  cases answer <;> cases certain <;>
    simp [reports.detection.read,(Admit.expr_iff ..).mpr stored,spelling,scope.Scopes.site,
      fetch,position,useSite,participating,Roles.reference bound,two,work,miss,
      reports.detection.Reports.detect]

end RustM4.Propagation
