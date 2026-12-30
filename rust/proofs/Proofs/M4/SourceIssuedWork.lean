import Proofs.M4.SourceWaitingOrder

/-! A fresh request changes the tail only when it installs a parsed
module. In that case the new work belongs to the unit just installed
and the caller's completion is below all of it. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

inductive Issued (l : Loader) (g : graph.Graph) (r : Request) (item : SourceImage.Resource)
    (k : Loader) (h : graph.Graph) (out : reports.Reports) (todo : List Step) :
    List Step → Prop where
  | unchanged : h = {g with names := h.names} → Issued l g r item k h out todo todo
  | child {room text} {v : Requests} {s sources arena root a left held} {xs : Sites} :
      r.context.depth.val < l.limits.depth.val →
      l.state.requests.val.length < l.limits.count.val →
      Loading.nested l.profile r (some room) →
      v.val = l.state.requests.val ++ [r.target.url] →
      item.response = .Source text →
      Saved (sent l v) g r room text s sources →
      s.tree.diagnostics.errors.val = 0 → within s room.height →
      Placed (Imported.next l) s g arena root a left →
      h = tag arena (Imported.next l) root a →
      modules.discover.sites h l.directive (Imported.start root) = .ok xs →
      Recorded k.state (Imported.next l) (installed g (Imported.next l) s root) →
      Issued l g r item k h out todo (Loading.visits (Imported.child (Imported.next l) r held)
        xs.val ++ .Complete r (Imported.next l) out.errors :: todo)

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

theorem issued_stack (room : l.state.sources.val.length < Usize.max)
    (step : Fetch l g n r item units todo k h out ids tasks) : Issued l g r item k h out todo tasks := by
  cases step with
  | depth | count | nested => exact .unchanged rfl
  | @request width _ _ _ _ _ v depth count fit log answer =>
    generalize fromItem : item.response = response at answer
    cases answer with
    | failed | cancelled => exact .unchanged rfl
    | @source text _ _ _ _ _ reply =>
      cases reply with
      | length | aggregate | invalid | deep => exact .unchanged rfl
      | @entered s sources out arena root a left held k xs saved clean low put _ _ _ scan eq =>
        refine .child (room := width) (v := v) (s := s) (sources := sources)
          (arena := arena) (root := root) (a := a) (left := left) (held := held) (xs := xs)
          depth count fit log fromItem saved clean low put rfl scan ?_
        have addedSource := (Imported.added (l := sent l v) (text := text) room saved.table).1
        rw [eq]
        exact written addedSource (installed g (Imported.next l) s root)

end RustM4.SourceAdmission.SourceBranches
