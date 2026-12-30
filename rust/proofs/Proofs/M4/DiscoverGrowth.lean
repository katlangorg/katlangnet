import Proofs.M4.DiscoverSuffix
import Proofs.M4.ImportScanSpace

/-! Bound just the new region of an imported graph by the parser
charge of the response that caused it. No term of an earlier
document is charged a second time. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel RustM2 Lowering Configured.Absent Imported modules.acquire

def ScanRate (price : Nat) :=
  ∀ (t : Slice U16) cap profile d, parser.parse t cap profile = .ok d →
    d.diagnostics.errors.val = 0 → volume d.tree ≤ price * t.val.length + 296

theorem scan_rate : ScanRate 700 := by
  intro t cap profile d read _
  apply (Configured.Absent.charge read).trans
  have := ParserRoom.Meter.source_cells read
  omega

variable {g h : graph.Graph} {s : modules.source.Source} {u : graph.Unit}
  {l : Loader} {text : Imported.Text} {v : Sources} {room : modules.acquire.Room} {r : Request}
  {root : graph.Instance} {a : graph.Algorithm} {left price : Nat}

def added (g h : graph.Graph) :=
  (h.bodies.val.length - g.bodies.val.length) + (h.nodes.val.length - g.nodes.val.length)

private theorem lowered {t : Slice U16} {d : raw.Document}
    (index : Words.Indexed g.names) (fit : Budget u g t d)
    (write : lower.append u t d g = .ok (baseOf u g,h)) :
    added g h ≤ volume d.tree := by
  obtain ⟨mid,_,_,_,_,_,len,_,_,_,_,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at write
  obtain ⟨_,call,done⟩ := returned write
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have change := Growth.owners tail (by simp [enumerated]) call
  have limit := change.fits
  have := change.adds.bodies
  have := change.adds.nodes
  have := sizes.nodes
  unfold size at limit
  unfold volume added
  omega

theorem region (entry : Saved l g r room text s v) (clean : s.tree.diagnostics.errors.val = 0)
    (put : Placed (next l) s g h root a left)
    (rate : Rate price) (cap : Capacity g (spare price l + 296)) :
    added g (tag h (next l) root a) ≤ volume s.tree.tree := by
  obtain ⟨ready,space⟩ := entry.budget clean rate cap
  have read := entry.parsed
  have same : s.text = text := congrArg modules.source.Source.text entry.entry
  rw [←same] at read
  have fit := budget (u := next l) read (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
  have bound := lowered ready.indexed fit put.appended.1
  simpa only [added,tag,Lowering.put,RustM3.write_val,List.length_set] using bound

end RustM4.SourceImage.Discovery
