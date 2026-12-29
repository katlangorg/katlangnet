import Proofs.M4.ExtentPath
import Proofs.M4.ExtentPut

/-! When the copy starts the list leaves the pending keys.
Its width remains available separately. Each copied item spends
one unit, including an item recovered into a new dot path. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open Blocks (Typed)

variable {src : raw.Bundle} {idx : Usize}

theorem Valid.raise (h : Valid a ks k) (more : k ≤ l) : Valid a ks l :=
  ⟨h.held,h.rows,h.terms,fun z => (h.widths z).trans more,
    fun z mem => (h.links z mem).trans more,h.pending.trans more,
    fun z mem => (h.opens z mem).trans more⟩

def Room (a : raw.Tree) (s : parser.Stack) (src : raw.Bundle) (idx : Usize) :=
  ∃ xs, Machine.Pending s xs ∧ Typed xs false ∧ (∀ x ∈ xs, Slot a x) ∧
    ∃ k, Valid a (keys xs) k ∧ k + (xs.map pending).sum ≤ stock a ∧
      ∀ scope ∈ a.bodies.val, width a scope.opens.val + reserve a (keys xs) +
        (width a src.val - idx.val) ≤ k

theorem Room.done (h : Room a s src idx) : Idle a s := by
  obtain ⟨xs,prior,t,slots,k,ok,cap,_⟩ := h
  exact ⟨xs,prior,t,slots,k,ok,cap⟩

theorem Room.move (h : Room a s src idx) (step : Path.Fixed a s b u) : Room b u src idx := by
  obtain ⟨xs,prior,t,slots,k,ok,cap,room⟩ := h
  have move := step.tree (keys xs)
  obtain ⟨j,post,bound⟩ := move.apply ok
  have larger : stock a ≤ stock b := by
    have := move.nodes
    simp only [stock,step.bundles,step.scopes]
    omega
  refine ⟨xs,by rwa [step.stack],t,fun z m => move.toGrowth.slot (slots _ m),
    max j k,post.raise (le_max_left ..),by omega,?_⟩
  have same : ∀ i, width b i = width a i := by simp [width,step.bundles]
  have equal : reserve b (keys xs) = reserve a (keys xs) :=
    Meter.reserve_same fun i _ => same i
  intro l m
  rw [step.scopes] at m
  rw [same,same,equal]
  exact (room l m).trans (le_max_right ..)

theorem release (prior : Machine.Pending s xs) (t : Typed xs false)
    (slots : ∀ z ∈ xs, Slot a z) (v : Valid a (src.val :: keys xs) k)
    (cap : k + (xs.map pending).sum ≤ stock a) :
    Room a s src 0#usize ∧ ∀ l ∈ a.bodies.val, l.opens.val ≠ src.val := by
  have amount : reserve a (src.val :: keys xs) = width a src.val + reserve a (keys xs) := rfl
  have held : Protected a (keys xs) :=
    ⟨(List.nodup_cons.mp v.held.1).2,fun j m => v.held.2.1 _ (.tail _ m),
      fun l m => ⟨(v.held.2.2 _ m).1,fun h => (v.held.2.2 _ m).2 (.tail _ h)⟩⟩
  refine ⟨⟨xs,prior,t,slots,k,⟨held,v.rows,v.terms,v.widths,v.links,?_,?_⟩,cap,?_⟩,?_⟩
  · have := v.pending
    rw [amount] at this
    omega
  · intro l m
    have := v.opens l m
    rw [amount] at this
    omega
  · intro l m
    have := v.opens l m
    rw [amount] at this
    change width a l.opens.val + reserve a (keys xs) + (width a src.val - 0) ≤ k
    omega
  intro l m eq
  exact (v.held.2.2 _ m).2 (List.mem_cons.mpr (.inl eq))

end RustM4.ParserRoom.Extent
