import Proofs.M4.GainAnswer

/-! The Grace reason depends on the binding kind. Derive which
question is asked from the stored use. A pending owner that can
replace the open wins before any provider is consulted. -/

namespace RustM4.GraceReason

open Aeneas.Std katlang_kernel «structure» gain RustM2 FixedMiss Propagation
open reports.detection

/-- A bare use in a waiting clause. The two counts on the written
marker are arbitrary, including prefix and postfix runs. -/
structure Use (g : graph.Graph) (s : scope.Scopes) (f : Facts) (sugar : graph.Node)
    (whereAt : graph.Instance) (key : graph.Name) where
  core : graph.Node
  first : Usize
  last : Usize
  occ : scope.Occurrence
  site : s.sites.val[sugar.val]? = some (some occ)
  owner : occ.owner = whereAt
  marker : graph.Expression
  node : g.nodes.val[sugar.val]? = some marker
  form : marker.term = .Grace core first last
  operand : graph.Expression
  inner : g.nodes.val[core.val]? = some operand
  spelling : operand.term = .Read key
  level : scope.Level
  atLevel : s.levels.val[whereAt.val]? = some level
  inside : level.region ≠ 0#usize
  body : graph.Algorithm
  written : g.bodies.val[whereAt.val]? = some body
  binding : Reference
  found : f.references.val[core.val]? = some binding

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {n : graph.Node}
    {id provider : graph.Instance} {key : graph.Name} {ids : List graph.Instance}
    {map : overlay.Map} {st : reports.detection.State} {b : Bool} {cache : Gains}

def result (g : graph.Graph) (n : graph.Node) (key : graph.Name) (st : reports.detection.State)
    (prior : reports.Reports) (why : Ineffective) (fixed : Bool) (cache : Gains) :
    Result (reports.detection.State × reports.Reports) := do
  let next := {st with gains := cache}
  if fixed then
    let reports ← reports.detection.Reports.detect prior g n (.Grace key why)
    Result.ok (next,reports)
  else Result.ok (next,prior)

private theorem plain_core (u : Use g s f n id key) :
    «structure».plain g n = .ok u.core := by
  have one : plain_loop g u.core = .ok u.core := by
    rw [plain_loop]
    simp [(Admit.expr_iff ..).mpr u.inner,u.spelling]
  rw [«structure».plain,plain_loop]
  simp [(Admit.expr_iff ..).mpr u.node,u.form,one]

set_option maxHeartbeats 1400000 in
private theorem emit (u : Use g s f n id key)
    (bare : reports.detection.edge g s f u.core = .ok none)
    {why : Ineffective}
    (reason : ineffective g f map (u.core,key) id none = .ok (some why))
    (gate : fixed_marker g s f map (u.core,id) (none,why) st.gains = .ok (b,cache))
    (prior : reports.Reports) :
    grace g s f map n st prior = result g n key st prior why b cache := by
  have active : u.level.region.val ≠ 0 := fun h => u.inside (UScalar.eq_of_val_eq h)
  cases decided : st.decided <;> cases b <;>
    simp [grace,scope.Scopes.site,fetch,u.site,(Admit.expr_iff ..).mpr u.node,
      plain_core u,u.form,bare,(Admit.expr_iff ..).mpr u.inner,u.spelling,u.owner,reason,
      scope.Scopes.level,u.atLevel,active,decided,gate,result]

/-- At the production reporter, one provider and multiple providers
give the same marker reason. The diagnostic of ambiguity is separate. -/
theorem opened (u : Use g s f n id key)
    (bare : reports.detection.edge g s f u.core = .ok none)
    (opened : (∃ m, u.binding.resolution = .Opened provider m) ∨
      u.binding.resolution = .Ambiguous provider)
    (step : st.gains.opened_reason g s f id key provider = .ok (b,cache))
    (prior : reports.Reports) :
    grace g s f map n st prior = result g n key st prior .Opened b cache := by
  apply emit u bare
  · rcases opened with ⟨m,hit⟩|hit <;>
      simp [ineffective,(Admit.body_iff ..).mpr u.written,Roles.reference u.found,hit]
  rcases opened with ⟨m,hit⟩|hit <;>
    simp [fixed_marker,scope.Scopes.level,fetch,u.atLevel,u.inside,
      (Admit.expr_iff ..).mpr u.inner,u.spelling,Roles.reference u.found,hit,step]

theorem enclosing (u : Use g s f n id key)
    (bare : reports.detection.edge g s f u.core = .ok none)
    (bound : u.binding.resolution = .Parameter provider) (outer : provider ≠ id)
    (step : st.gains.enclosing_reason g s f provider key = .ok (b,cache))
    (prior : reports.Reports) :
    grace g s f map n st prior = result g n key st prior .Enclosing b cache := by
  apply emit u bare
  · have other : provider.val ≠ id.val := fun h => outer (UScalar.eq_of_val_eq h)
    simp [ineffective,(Admit.body_iff ..).mpr u.written,Roles.reference u.found,bound,other]
  simp [fixed_marker,scope.Scopes.level,fetch,u.atLevel,u.inside,
    (Admit.expr_iff ..).mpr u.inner,u.spelling,Roles.reference u.found,bound,step]

/-- An unrelated farther module cannot hide a fixed reason. -/
theorem fixed (u : Use g s f n id key)
    (bare : reports.detection.edge g s f u.core = .ok none)
    (hit : (∃ m, u.binding.resolution = .Opened provider m) ∨
      u.binding.resolution = .Ambiguous provider)
    (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s (some provider) (some id) true)
    (owners : Asked s f key id (some provider) [])
    (st : reports.detection.State) (prior : reports.Reports) :
    grace g s f map n st prior = result g n key st prior .Opened true st.gains := by
  apply opened u bare hit
  simp [Gains.opened_reason,scope.deferred.Scopes.fixed_opened,levels.run,immediate valid levels owners (.inr rfl) st.gains g]

/-- If an open can intervene, we must also prove a lasting supply.
The ordered list includes all potential owners, even a shadowed direct
use at the current level. No assumption here chooses the verdict. -/
theorem supply (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s (some provider) (some id) false)
    (owners : Candidates s f key (some id) ids) (room : ids.length < Usize.max)
    (start : Gains) (g : graph.Graph) :
    ∃ qs : alloc.vec.Vec Check, qs.val = ids.map (fun j => Check.Absent j key) ++
      [Check.Supplied id key] ∧
      start.opened_reason g s f id key provider = (do
        let (fixed,proof,uses) ← start.behind.settle g s f start.uses true (alloc.vec.Vec.deref qs)
        .ok (fixed,{start with behind := proof, uses := uses})) := by
  obtain ⟨xs,call,eq⟩ := owners.run valid (alloc.vec.Vec.new _) (by simp; omega)
  obtain ⟨qs,push,eq'⟩ := RustM2.push xs (.Supplied id key) (by simp [eq]; omega)
  exact ⟨qs,by simp [eq',eq],by simp [Gains.opened_reason,scope.deferred.Scopes.fixed_opened,levels.run,Facts.owners,call,push]⟩

/-- Once the dependency graph has been built, the actual Grace
report follows its least closure. This covers both a displaced
opened binding and one that survives a provisional candidate. -/
theorem decision (u : Use g s f n id key)
    (bare : reports.detection.edge g s f u.core = .ok none)
    (hit : (∃ m, u.binding.resolution = .Opened provider m) ∨
      u.binding.resolution = .Ambiguous provider)
    (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s (some provider) (some id) true)
    (owners : Asked s f key id (some provider) ids)
    (nonempty : ids ≠ []) (room : ids.length ≤ Usize.max)
    (st : reports.detection.State) (prior : reports.Reports) :
    ∃ qs : alloc.vec.Vec Check, qs.val = ids.map (fun j => Check.Absent j key) ∧
    ∀ {net : Net} {w : Evidence} {waiting cold : List Usize} {newUses : Uses}
      {first : Evidence} {roots : alloc.vec.Vec Usize},
      Evidence.settle_loop0 ⟨alloc.vec.Vec.deref qs,0⟩ st.gains.behind (alloc.vec.Vec.new Usize) =
        .ok (first,roots) →
      first.settle_loop1 g s f st.gains.uses true = .ok (expand w newUses) →
      Presented net w waiting cold →
      (∀ j ∈ roots.val, net.node j) →
      ∃ fixed z, (fixed = true ↔ ∀ j ∈ roots.val, Follows net j) ∧ Keeps w z ∧
        grace g s f map n st prior = result g n key st prior .Opened fixed
          {st.gains with behind := z, uses := newUses} := by
  obtain ⟨qs,keys,request⟩ := residual valid levels owners nonempty room st.gains g
  refine ⟨qs,keys,?_⟩
  intro net w waiting cold newUses first roots ask build data ok
  obtain ⟨fixed,z,call,keep,least⟩ := settle st.gains.behind ask build data ok
  refine ⟨fixed,z,least,keep,?_⟩
  apply opened u bare hit
  rw [Gains.opened_reason,scope.deferred.Scopes.fixed_opened,levels.run,bind_ok]
  simpa [call] using request

end RustM4.GraceReason
