import Proofs.M4.ImportFunds

/-! Separate discovery from allocation. The stack bound is needed
only for the sites of a real, clean child that fits this request.
A failed fetch needs a name slot but no parse or discovery. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

def Scannable (l : Loader) (g : graph.Graph) (r : Request) (room : Room) (text : Text)
    (todo : List Step) : Prop :=
  ∀ s v, Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 → within s room.height →
    ∀ h root a left, Placed (next l) s g h root a left → ∃ xs : Sites,
      modules.discover.sites (tag h (next l) root a) l.directive (start root) = .ok xs ∧
      todo.length + 1 + xs.val.length ≤ Usize.max

variable {l : Loader} {g : graph.Graph} {r : Request} {room : Room} {text : Text}
  {price : Nat} {todo : List Step}

theorem enough (rate : Rate price) (cap : Capacity g (spare price l + 296))
    (scan : Scannable l g r room text todo) : Enough l g r room text todo := by
  intro s v entry clean fits
  obtain ⟨ready,links⟩ := entry.budget clean rate cap
  exact ⟨_,ready,by omega,fun h root a => scan s v entry clean fits h root a _⟩

theorem fetch_space {item : Resource} (rate : Rate price) (cap : Capacity g (spare price l))
    (scan : r.context.depth.val < l.limits.depth.val →
      l.state.requests.val.length < l.limits.count.val →
      ∀ room, Loading.nested l.profile r (some room) →
        ∀ text, item.response = .Source text →
          ∀ v : Requests, v.val = l.state.requests.val ++ [r.target.url] →
            Scannable (sent l v) g r room text todo) :
    FetchRoom l g r item todo := by
  intro depth count nesting cost
  cases reply : item.response with
  | Source text =>
    intro v log
    exact enough rate (by rw [sent_cost count log];exact cap)
      (scan depth count nesting cost text reply v log)
  | Failed _ =>
    have room := cap.graph.space.words
    unfold spare at room
    omega
  | Cancelled => trivial

end RustM4.SourceImage.Imported
