import Proofs.M4.SourceSheetResolutionMoves
import Proofs.M4.SourceAnsweringCalm

/-! The ordering walk can mark spreads, change lowered references,
and arrange inputs. It preserves the solver's completion bit and the
answer at each original reference. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open katlang_kernel.«structure» Access.Root

private structure Fixed (f x : Facts) : Prop where
  done : x.settled = f.settled
  refs : ∀ i r, Points f i r → Points x i r

variable {g : graph.Graph} {s u : scope.Scopes} {f x y : Facts} {i : graph.Instance}

private theorem Fixed.refl (f) : Fixed f f := ⟨rfl,fun _ _ h => h⟩

private theorem Fixed.trans (a : Fixed f x) (b : Fixed x y) : Fixed f y :=
  ⟨b.done.trans a.done,fun i r p => b.refs i r (a.refs i r p)⟩

private theorem Fixed.summary {a back} (keep : Fixed f x) (edit : Facts.edit x i = .ok (a,back))
    (v : Summary) : Fixed f (back v) := by
  rw [(Lookup.Census.edited edit v).2]
  exact ⟨keep.done,keep.refs⟩

private theorem Fixed.lower {i : graph.Node} {r back} (keep : Fixed f x)
    (at_ : Facts.at x i = .ok (r,back)) (v : Reference) (same : v.resolution = r.resolution)
    (opened : v.open = r.open) : Fixed f (back v) := by
  refine keep.trans ⟨by rw [(Configured.SourceAnswering.at_read at_).2],?_⟩
  rintro n a ⟨_,read,kind⟩
  have calm := (Configured.SourceAnswering.Calm.refl x).write at_ v same opened
  obtain ⟨q,get,eq,_⟩ := calm.symm.ref read
  exact ⟨q,get,eq.trans kind⟩

private theorem members (g : graph.Graph) (f : Facts) : ∀ it x, Fixed f x →
    Returns (Fixed f) (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Fixed f x → Returns (Fixed f) (loop it x))
  · frame_admissible
  intro loop ih it x keep out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j {x with spreads := true} ⟨keep.done,keep.refs⟩ _ run
    exact ih j _ keep _ run

private theorem markers (g : graph.Graph) (f : Facts) : ∀ it x, Fixed f x →
    Returns (Fixed f) (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Fixed f x → Returns (Fixed f) (loop it x))
  · frame_admissible
  intro loop ih it x keep out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,scan,run⟩ := returned run
    exact ih j _ (members g f _ _ keep _ scan) _ run

private theorem occurrences (g : graph.Graph) (s : scope.Scopes) (f : Facts) : ∀ it x, Fixed f x →
    Returns (Fixed f) (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Fixed f x → Returns (Fixed f) (loop it x))
  · frame_admissible
  intro loop ih it x keep out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x keep _ run
    | some v =>
      obtain ⟨⟨r,_⟩,at_,run⟩ := returned run
      exact ih j _ (keep.lower at_ {r with lowered := some v} rfl rfl) _ run

private theorem votes (run : inputs.Facts.reorder_inputs f g s i = .ok x) : Fixed f x := by
  unfold inputs.Facts.reorder_inputs at run
  iterate 3 obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,kept,run⟩ := returned run
  have eq : f = y := by
    split at kept
    · obtain ⟨_,_,kept⟩ := returned kept
      exact (Prod.mk.inj (Result.ok_injective kept)).1
    exact (Prod.mk.inj (Result.ok_injective kept)).1
  subst y
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  exact (Fixed.refl f).summary edit _

private theorem level (run : order.Facts.order f g s i = .ok x) : Fixed f x := by
  unfold order.Facts.order at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,scan,run⟩ := returned run
  have keep := occurrences g s f _ _ (.refl f) _ scan
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨a,_⟩,edit,run⟩ := returned run
  have now := keep.summary edit {a with detected := v}
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact now.trans (votes run)
  cases Result.ok_injective run
  exact now

private theorem bodies (g : graph.Graph) (f : Facts) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Fixed f x → Returns (Fixed f) (order.Facts.order_inputs_loop1 it x g
      v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Fixed f x → Returns (Fixed f) (loop it x))
  · frame_admissible
  intro loop ih it x keep out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨_,step,run⟩ := returned run
    exact ih j _ (keep.trans (level step)) _ run

theorem ordered (run : order.Facts.order_inputs f g s = .ok (x,u)) :
    x.settled = f.settled ∧ ∀ i r, Points f i r → Points x i r := by
  unfold order.Facts.order_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,first,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,second,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  have one := markers g f _ _ (.refl f) _ first
  have two := bodies g f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one _ second
  exact ⟨two.done,two.refs⟩

end RustM4.Sheet.SourceSheetResolution
