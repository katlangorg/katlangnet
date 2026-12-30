import Proofs.M4.ImportRank
import Proofs.M4.MeterDocument

/-! Price the allocations for a response against its actual charge.
One request reserves the constant part even for an empty document.
The comparison vectors have their own offset, so the same bound
must hold on them independently of the lowering allocation count. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire
open Lowering (allocationCount Prepared)

def Rate (price : Nat) :=
  ∀ (t : Slice U16) cap profile d, parser.parse t cap profile = .ok d →
    d.diagnostics.errors.val = 0 →
    allocationCount d ≤ price * t.val.length + 296 ∧
    d.tree.links.val.length ≤ price * t.val.length + 296

theorem document_rate : Rate 700 := by
  intro t cap profile d read _
  have bound : ParserRoom.Meter.cells d.tree ≤ 700 * t.val.length + 296 := by
    have := ParserRoom.Meter.source_cells read
    omega
  refine ⟨(ParserRoom.Meter.covers read).trans bound,?_⟩
  unfold ParserRoom.Meter.cells ParserRoom.TablesUsed at bound
  omega

def spare (price : Nat) (l : Loader) :=
  price * (l.limits.aggregate.val - l.state.aggregate.val) + 296 * remaining l + 1

structure Capacity (g : graph.Graph) (amount : Nat) : Prop where
  graph : Prepared g amount
  links : g.links.val.length + amount ≤ Usize.max

variable {l : Loader} {g h : graph.Graph} {s : modules.source.Source} {text : Text}
  {v : Sources} {room : Room} {r : Request} {price i j : Nat}

theorem Capacity.less (cap : Capacity g i) (le : j ≤ i) : Capacity g j :=
  ⟨cap.graph.restrict le,(Nat.add_le_add_left le _).trans cap.links⟩

theorem Capacity.interned {names id word} (cap : Capacity g i) (le : 1 + j ≤ i)
    (insert : Words.Inserted g.names names id word) :
    Capacity {g with names} j :=
  ⟨((cap.graph.restrict le).word insert 0#usize).after,(cap.less (by omega : j ≤ i)).links⟩

theorem sent_cost {urls : Requests} {url : graph.Name}
    (room : l.state.requests.val.length < l.limits.count.val)
    (log : urls.val = l.state.requests.val ++ [url]) (price : Nat) :
    spare price (sent l urls) + 296 = spare price l := by
  simp only [spare,remaining,sent,log,List.length_append,List.length_singleton]
  omega

theorem Saved.cost (entry : Saved l g r room text s v) (price : Nat) :
    spare price (logged l text v) + price * text.val.length = spare price l := by
  have fit := entry.paid
  have high : l.limits.aggregate.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt l.limits.aggregate.hBounds
  have eq : (logged l text v).state.aggregate.val = l.state.aggregate.val + text.val.length := by
    simp [logged,charged,Structural.saturated]
    omega
  have split : (l.limits.aggregate.val - (logged l text v).state.aggregate.val) +
      text.val.length = l.limits.aggregate.val - l.state.aggregate.val := by omega
  have mul := congrArg (price * ·) split
  rw [Nat.mul_add] at mul
  unfold spare
  change price * (l.limits.aggregate.val - (logged l text v).state.aggregate.val) +
    296 * remaining l + 1 + price * text.val.length = _
  omega

theorem Saved.budget (entry : Saved l g r room text s v)
    (clean : s.tree.diagnostics.errors.val = 0) (rate : Rate price)
    (cap : Capacity g (spare price l + 296)) :
    Prepared g (allocationCount s.tree + spare price (logged l text v)) ∧
      g.links.val.length + s.tree.tree.links.val.length + spare price (logged l text v) ≤ Usize.max := by
  obtain ⟨one,two⟩ := rate _ _ _ _ entry.parsed clean
  rw [RustM2.deref_val] at one two
  have := entry.cost price
  have links := cap.links
  exact ⟨cap.graph.restrict (by omega),by omega⟩

end RustM4.SourceImage.Imported
