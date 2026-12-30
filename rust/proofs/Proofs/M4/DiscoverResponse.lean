import Proofs.M4.DiscoverGrowth

/-! Charge a successful child scan to the space reserved by its
request and the aggregate units actually consumed. The caller has
popped the current task. Its slot can hold the completion task. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Configured.Absent Imported modules.acquire

structure Region (base g : graph.Graph) (root : graph.Instance) : Prop where
  edges : Ownership.Edges g
  readable : Readable g
  single : Single g root
  fresh : ∀ j, Needed g root j → Since base j

variable {l : Loader} {g h : graph.Graph} {r : Request} {room : Room}
  {text : Imported.Text} {s : modules.source.Source} {v : Sources}
  {root : graph.Instance} {a : graph.Algorithm} {left price : Nat}
  {todo : List Step}

def Regions (l : Loader) (g : graph.Graph) (r : Request) (room : Room)
    (text : Imported.Text) : Prop :=
  ∀ s v, Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 →
    within s room.height → ∀ h root a left, Placed (next l) s g h root a left →
      Region g (tag h (next l) root a) root

theorem child_scan (entry : Saved l g r room text s v)
    (clean : s.tree.diagnostics.errors.val = 0) (put : Placed (next l) s g h root a left)
    (facts : Region g (tag h (next l) root a) root)
    (rate : Rate price) (cost : ScanRate price) (cap : Capacity g (spare price l + 296)) :
    ∃ xs : Sites, modules.discover.sites (tag h (next l) root a) l.directive (start root) = .ok xs ∧
      xs.val.length + spare price (logged l text v) ≤ spare price l + 296 := by
  have inside : root.val < (tag h (next l) root a).bodies.val.length := by
    simpa only [tag,Lowering.put,RustM3.write_val,List.length_set] using
      (List.getElem?_eq_some_iff.mp put.atRoot).choose
  obtain ⟨_,u,plan,slots⟩ :=
    (local_count facts.edges inside facts.single facts.fresh).compact facts.readable
  have count := region entry clean put rate cap
  unfold added at count
  have charge := cost _ _ _ _ entry.parsed clean
  rw [RustM2.deref_val] at charge
  have balance := entry.cost price
  have := cap.links
  obtain ⟨xs,read,len⟩ :=
    bounded facts.edges facts.readable l.directive (start root) plan (by omega)
  exact ⟨xs,read,by omega⟩

theorem child_space (rate : Rate price) (cost : ScanRate price)
    (cap : Capacity g (spare price l + 296))
    (reserved : (todo.length + 1 + (spare price l + 296) : Nat) ≤ Usize.max)
    (ranges : Regions l g r room text) :
    Scannable l g r room text todo := by
  intro s v entry clean height h root a left put
  obtain ⟨xs,read,len⟩ := child_scan entry clean put
    (ranges s v entry clean height h root a left put) rate cost cap
  exact ⟨xs,read,by omega⟩

end RustM4.SourceImage.Discovery
