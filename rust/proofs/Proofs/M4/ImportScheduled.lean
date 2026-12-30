import Proofs.M4.ImportRun

/-! Scheduling a freshly rooted document. The load sites stay in
source order, in front of this unit's completion and every outstanding
task of the caller. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l : Loader} {g h v : graph.Graph} {s : modules.source.Source}
  {root : graph.Instance} {a : graph.Algorithm} {left : Nat}
  {r : Request} {u : graph.Unit} {room : Usize} {todo : List Step}
  {loads : alloc.vec.Vec modules.discover.Load}
  {resources : List Resource} {units : List graph.Unit} {events : List modules.source.Splice}

theorem Placed.schedule (put : Placed u s g h root a left)
    (atUnit : Recorded l.state u s) (blank : s.root = none)
    (old : History resources l.state v g units events)
    (active : l.active.val[r.target.index.val]? = some false) (fits : within s room)
    (stack : Stack l.work todo)
    (found : modules.discover.sites (tag h u root a) l.directive (start root) = .ok loads)
    (capacity : todo.length + 1 + loads.val.length ≤ Usize.max) (n : reports.Reports) :
    ∃ k out held, Loader.parsed l g n r u room = .ok (k,tag h u root a,out) ∧
      Relayed r u s.tree.diagnostics n out ∧ Request.held r = .ok held ∧
      k = entered l r (replace l.state u (installed g u s root)) k.work ∧
      Stack k.work (Loading.visits (child u r held) loads.val ++ .Complete r u out.errors :: todo) ∧
      History resources k.state v (tag h u root a) (units ++ [u]) events ∧
      Lowering.Prepared (tag h u root a) left := by
  obtain ⟨out,notes⟩ := warnings r u s.tree.diagnostics n
  obtain ⟨w,push,pending⟩ := stack.push (.Complete r u out.errors) (by omega)
  let held := core.num.Usize.saturating_add
    (core.num.Usize.saturating_add r.context.base r.literal.level) 4#usize
  have cost : Request.held r = .ok held := by simp [Request.held,lift,held]
  let init := entered l r (replace l.state u (installed g u s root)) w
  obtain ⟨after,scan,ordered⟩ := Loading.schedule (l := init) pending (child u r held)
    found capacity
  exact ⟨{init with work := after},out,held,
    put.parsed atUnit active fits notes push cost scan,notes,cost,rfl,ordered,
    put.install atUnit blank old⟩

end RustM4.SourceImage.Imported
