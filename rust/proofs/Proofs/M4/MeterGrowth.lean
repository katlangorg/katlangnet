import Proofs.M4.MeterCost

/-! Existing receivers and open destinations stay valid as the
tables grow. Preserving pending bundle lengths leaves their full
normalization reserve available. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Blocks (Growth Extension)

variable {keys : List Nat} {f : raw.Form}

theorem Edge.grow (edge : Edge a f i) (step : Growth a b) : Edge b f i := by
  cases f <;> try exact trivial
  case Dot =>
    obtain ⟨le,e,get,lt⟩ := edge
    exact ⟨le,e,step.nodes _ _ get,lt⟩
  obtain ⟨e,get,le⟩ := edge
  exact ⟨e,step.nodes _ _ get,le⟩

theorem Ranked.read (h : Ranked a) {e} (get : raw.Tree.expr a n = .ok e) :
    Edge a e.form e.chain.val := h _ (List.mem_of_getElem? (Blocks.read_node get))

theorem Protected.grow (ok : Protected a keys) (step : Growth a b) : Protected b keys := by
  obtain ⟨nd,fit,guarded⟩ := ok
  refine ⟨nd,fun k h => (fit k h).trans_le step.bundles,?_⟩
  intro s mem
  rcases step.opens s mem with ⟨t,h,eq⟩ | ⟨low,high⟩
  · rw [←eq]
    exact ⟨(guarded t h).1.trans_le step.bundles,(guarded t h).2⟩
  exact ⟨high,fun used => Nat.not_lt_of_le low (fit _ used)⟩

theorem reserve_same (same : ∀ i ∈ keys, width b i = width a i) :
    reserve b keys = reserve a keys := by
  unfold reserve
  rw [List.map_congr_left same]

theorem widths (same : ∀ i ∈ keys, b.bundles.val[i]? = a.bundles.val[i]?) :
    reserve b keys = reserve a keys := by
  apply reserve_same
  intro i h
  simp [width,same i h]

theorem settled (valid : Valid b keys)
    (bound : footprint b ≤ footprint a + i) (same : reserve b keys = reserve a keys) :
    Valid b keys ∧ load b keys ≤ load a keys + i := by
  refine ⟨valid,?_⟩
  rw [load,load,same]
  omega

theorem Ranked.same (h : Ranked a) (nodes : b.nodes = a.nodes) : Ranked b := by
  intro e mem
  rw [nodes] at mem
  have edge := h e mem
  cases shape : e.form <;> rw [shape] at edge <;> try exact trivial
  all_goals simp only [Edge,nodes];exact edge

theorem fixed (nodes : b.nodes = a.nodes) (bodies : b.bodies = a.bodies)
    (bundles : b.bundles = a.bundles) (bound : footprint b ≤ footprint a + i) : Spent a b i := by
  intro keys valid
  refine settled ?_ bound (widths (fun _ _ => by rw [bundles]))
  constructor
  · exact valid.ranked.same nodes
  simpa only [Protected,bodies,bundles] using valid.guarded

theorem extension (move : Extension a b) (nodes : b.nodes = a.nodes)
    (bound : footprint b ≤ footprint a + i) : Spent a b i := by
  intro keys valid
  refine settled ?_ bound (widths (fun k h => move.previous k (valid.guarded.2.1 k h)))
  exact ⟨valid.ranked.same nodes,valid.guarded.grow move.toGrowth⟩

end RustM4.ParserRoom.Meter
