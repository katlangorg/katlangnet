import Proofs.M4.SettlementLevels

/-! A trace of updates to the scope table during settlement. Each
name step records the actual index operation. An open may set the
uncertainty flag on a level without changing any index. -/

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel

inductive Updates : scope.Scopes → scope.Scopes → Prop
  | refl (s) : Updates s s
  | promoted {s origin} {id : graph.Instance} {v : scope.Binding} {idx}
      (earlier : Updates s origin)
      (step : scope.Index.replace s.inferred id v.capture.name v = .ok idx) :
      Updates {s with inferred := idx} origin
  | excluded {s origin id n fresh idx}
      (earlier : Updates s origin)
      (step : scope.Index.insert s.excluded id n () = .ok (fresh,idx)) :
      Updates {s with excluded := idx} origin
  | flag {s origin} {id : graph.Instance} {l : scope.Level}
      (earlier : Updates s origin) (read : s.levels.val[id.val]? = some l) :
      Updates (locate s id {l with uncertain_open := true}) origin

theorem Updates.tracks {s t origin : scope.Scopes} (steps : Updates t s)
    (start : Tracks s origin) : Tracks t origin := by
  revert start
  induction steps with
  | refl => exact id
  | promoted _ _ ih | excluded _ _ ih => exact fun h => (ih h).same rfl rfl rfl rfl rfl
  | flag _ read ih => exact fun h => (ih h).flag read

end RustM4.Ownership.Settlement
