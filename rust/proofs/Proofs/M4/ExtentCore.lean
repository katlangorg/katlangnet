import Proofs.M4.AbsentFinal

/-! Bound the widths that the loader enumerates by the physical
slots already counted for lowering. A completed open destination
may grow by the size of an entire scratch list. Keep the sum of
pending list widths available beside every such destination. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

def stock (a : raw.Tree) :=
  a.nodes.val.length + a.bundles.val.length + a.bodies.val.length

theorem stock_bound (a : raw.Tree) : stock a ≤ Meter.cells a := by
  unfold stock Meter.cells TablesUsed
  omega

structure Valid (a : raw.Tree) (ks : List Nat) (k : Nat) : Prop where
  held : Protected a ks
  rows : ∀ s ∈ a.bodies.val, s.output.val < a.bundles.val.length
  terms : ∀ e ∈ a.nodes.val, Indexed a e.form
  widths : ∀ i, width a i ≤ k
  links : ∀ vs ∈ a.links.val, vs.val.length ≤ k
  pending : reserve a ks ≤ k
  opens : ∀ s ∈ a.bodies.val, width a s.opens.val + reserve a ks ≤ k

theorem Valid.indices (v : Valid a ks k) (small : k ≤ stock a)
    (bound : Meter.cells a ≤ 2936013796) : Indices a := by
  have huge := Driver.platform
  have := stock_bound a
  refine ⟨fun s m => ⟨(v.held.2.2 s m).1,v.rows s m⟩,v.terms,?_,?_⟩
  · intro vs m
    obtain ⟨h,read⟩ := List.mem_iff_getElem?.mp m
    have low := v.widths h
    simp [width,read] at low
    omega
  intro vs m
  have := v.links vs m
  omega

structure Growth (a b : raw.Tree) : Prop where
  nodes : a.nodes.val.length ≤ b.nodes.val.length
  bundles : a.bundles.val.length ≤ b.bundles.val.length
  links : a.links.val.length ≤ b.links.val.length

theorem Growth.refl (a) : Growth a a := ⟨le_rfl,le_rfl,le_rfl⟩

theorem Growth.trans (ab : Growth a b) (bc : Growth b c) : Growth a c :=
  ⟨ab.nodes.trans bc.nodes,ab.bundles.trans bc.bundles,ab.links.trans bc.links⟩

theorem Growth.indexed {f : raw.Form} (h : Growth a b) (old : Indexed a f) : Indexed b f := by
  cases f <;> try exact trivial
  case Dot _ _ xs _ => cases xs <;> first | exact trivial | exact Nat.lt_of_lt_of_le old h.bundles
  case Call => exact ⟨old.1.trans_le h.nodes,old.2.trans_le h.bundles⟩
  case Comparison => exact Nat.lt_of_lt_of_le old h.links
  all_goals exact Nat.lt_of_lt_of_le old h.bundles

/-- At equal width a new expression can fund the next consumer.
The consumer may use that unit for a single list or comparison write. -/
structure Change (a : raw.Tree) (ks : List Nat) (b : raw.Tree) (ls : List Nat)
    (spent saved : Nat) : Prop extends Growth a b where
  apply : ∀ {k}, Valid a ks k → ∃ j, Valid b ls j ∧ j + stock a + saved ≤ k + stock b + spent

def Pays (a b : raw.Tree) (spent saved : Nat) := ∀ ks, Change a ks b ks spent saved

abbrev Stable (a b : raw.Tree) := Pays a b 0 0

theorem Change.refl (a ks i) : Change a ks a ks i i :=
  ⟨.refl _,fun v => ⟨_,v,le_rfl⟩⟩

theorem Change.less (h : Change a ks b ls i j) (bound : i + l ≤ k + j) :
    Change a ks b ls k l := by
  refine ⟨h.toGrowth,?_⟩
  intro m v
  obtain ⟨z,next,cap⟩ := h.apply v
  exact ⟨z,next,by omega⟩

theorem Change.trans {other : List Nat} (h : Change a ks b ls i j)
    (step : Change b ls c other j k) : Change a ks c other i k := by
  refine ⟨h.toGrowth.trans step.toGrowth,?_⟩
  intro m v
  obtain ⟨z,next,cap⟩ := h.apply v
  obtain ⟨y,post,after⟩ := step.apply next
  exact ⟨y,post,by omega⟩

theorem Pays.less (h : Pays a b i j) (bound : i + l ≤ k + j) : Pays a b k l :=
  fun _ => (h _).less bound

theorem Pays.stable (h : Pays a b 0 i) : Stable a b := h.less (Nat.zero_le _)

theorem Pays.trans (h : Pays a b i j) (step : Pays b c j k) : Pays a c i k :=
  fun _ => (h _).trans (step _)

theorem Pays.refl (a i) : Pays a a i i := fun _ => .refl _ _ _

end RustM4.ParserRoom.Extent
