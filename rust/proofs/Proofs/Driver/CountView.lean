import Proofs.Driver.OpenStart

/-! The compact view preserves each singleton list layer and the count exposed by a spread. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {a : Point} {v : Reader}

variable {x : Pat}

variable {view : counts.View} {price fee : Nat} {xs : List Known} {x' : Known} {list : Bool}
  {n : raw.Node}

/-- Singleton lists add a level to a view. Every other sequence or
list has its full count in the base field. The represented arm of a
singleton sequence is already the item. -/
inductive ViewOf : counts.View → Known → Prop where
  | scalar : ViewOf ⟨1#usize,0#usize⟩ .scalar
  | sequence {xs : List Known} {n : Usize} : xs.length ≠ 1 → n.val = xs.length →
    ViewOf ⟨n,0#usize⟩ (.seq xs)
  | list {xs : List Known} {n : Usize} : xs.length ≠ 1 → n.val = xs.length →
    ViewOf ⟨n,0#usize⟩ (.list xs)
  | one {x : Known} {v : counts.View} {k : Usize} : ViewOf v x → k.val = v.lists.val+1 →
    ViewOf ⟨v.base,k⟩ (.list [x])

structure Account (view : counts.View) (x : Known) (price : Nat) : Prop where
  valid : ViewOf view x
  base : view.base.val ≤ price
  layers : view.lists.val < price

theorem Account.weaken (h : Account view x' price) (le : price ≤ fee) :
    Account view x' fee := ⟨h.valid,h.base.trans le,h.layers.trans_le le⟩

theorem Account.width (h : Account view x' price) :
    ∃ n : Usize, counts.View.count view = .ok n ∧ n.val = x'.contents.length ∧ n.val ≤ price := by
  obtain ⟨valid,base,layers⟩ := h
  cases valid with
  | scalar => exact ⟨1#usize,by simp [counts.View.count],rfl,base⟩
  | sequence ne size | list ne size =>
    exact ⟨_,by simp [counts.View.count],size,base⟩
  | one _ eq =>
    refine ⟨1#usize,?_,rfl,?_⟩
    · simp [counts.View.count,UScalar.lt_equiv,eq]
    simp at layers ⊢;omega

theorem Account.item (h : Account view x' price) (one : x'.contents.length = 1) :
    ∃ v y, counts.View.item view = .ok v ∧ x'.contents = [y] ∧ Account v y price := by
  obtain ⟨valid,base,layers⟩ := h
  cases valid with
  | scalar =>
    have zero : core.num.Usize.saturating_sub 0#usize 1#usize = 0#usize :=
      UScalar.eq_of_val_eq (by simp [sub_val])
    exact ⟨_,_,by simp [counts.View.item,lift,zero],rfl,.scalar,base,layers⟩
  | sequence ne _ | list ne _ => exact False.elim (ne one)
  | @one x v k prev eq =>
    have back : core.num.Usize.saturating_sub k 1#usize = v.lists :=
      UScalar.eq_of_val_eq (by simp [sub_val,eq])
    refine ⟨v,x,?_,rfl,prev,base,?_⟩
    · simp [counts.View.item,lift,back]
    change k.val < price at layers
    omega

end

/-! Each included term appends one position unless an explicit spread opens it. -/

section

variable {u : raw.Tree} {a : Point} {v : Reader}

variable {x : Pat} {i : Nat}

variable {view : counts.View} {rows out : counts.Rows} {price fee : Nat} {xs ys : List Known}
  {x' : Known} {list spread : Bool} {e : Term} {b : raw.Bundle} {n : raw.Node}

structure Totals (rows : counts.Rows) (xs : List Known) (price : Nat) : Prop where
  total : rows.total.val = xs.length
  width : xs.length ≤ price
  single : ∀ x, xs = [x] → Account rows.only x price

def freshRows (id : raw.Bundle) (list : Bool) : counts.Rows :=
  ⟨id,0#usize,list,0#usize,⟨0#usize,0#usize⟩⟩

theorem initialTotal (id : raw.Bundle) (list : Bool) :
    Totals (freshRows id list) [] 0 :=
  ⟨rfl,le_rfl,by simp⟩

theorem Totals.step (h : Totals rows xs price) (i : Usize) :
    Totals {rows with index := i} xs price := ⟨h.total,h.width,h.single⟩

theorem Totals.merge (h : Totals rows xs price) (add : ys.length ≤ fee)
    {k : Usize} (eq : k.val = xs.length + ys.length)
    (one : ∀ x, ys = [x] → Account view x fee)
    (zero : ys = [] → view = rows.only) :
    Totals {rows with total := k, «only» := view} (xs ++ ys) (price+fee) := by
  refine ⟨by simpa using eq,by rw [List.length_append];exact Nat.add_le_add h.width add,?_⟩
  intro x single
  cases xs with
  | nil => exact (one x single).weaken (by omega)
  | cons y xs =>
    simp at single
    obtain ⟨rfl,a,b⟩ := single
    subst xs ys
    have same := zero rfl
    rw [same]
    exact (h.single _ rfl).weaken (by omega)

def gives (spread : Bool) (x : Known) := if spread then x.contents else [x]

structure Added (rows out : counts.Rows) : Prop where
  id : out.bundle = rows.bundle
  index : out.index = rows.index
  list : out.list = rows.list

theorem Totals.more (h : Totals rows xs price) (v : Account view x' fee)
    (room : price + fee ≤ Usize.max) (spread : Bool) :
    ∃ out, counts.Rows.include rows view spread = .ok out ∧ Added rows out ∧
      Totals out (xs ++ gives spread x') (price+fee) := by
  obtain ⟨n,run,size,fit⟩ := v.width
  have enough := h.width
  have nonzero : 0 < fee := Nat.zero_lt_of_lt v.layers
  cases spread with
  | false =>
    have bound : rows.total.val + (1#usize).val ≤ Usize.max := by rw [h.total];simp;omega
    refine ⟨{rows with total := core.num.Usize.saturating_add rows.total 1#usize, «only» := view},
      ?_,⟨rfl,rfl,rfl⟩,h.merge (view := view) (ys := [x']) nonzero
      (k := core.num.Usize.saturating_add rows.total 1#usize) ?_ ?_ (by simp)⟩
    · simp [counts.Rows.include,lift]
    · simp [add_val _ _ bound,h.total]
    intro x e
    cases e
    exact v
  | true =>
    have plus := add_val rows.total n (by rw [h.total];omega)
    rw [h.total,size] at plus
    by_cases single : n = 1#usize
    · have eq : x'.contents.length = 1 := by rw [← size,single];rfl
      obtain ⟨u,x,got,known,proof⟩ := v.item eq
      refine ⟨{rows with total := core.num.Usize.saturating_add rows.total n, «only» := u},
        ?_,⟨rfl,rfl,rfl⟩,h.merge (view := u) (ys := x'.contents)
        (size ▸ fit) plus ?_ ?_⟩
      · simp [counts.Rows.include,run,lift,ite_eq_left single,got]
      · intro y e
        rw [known,List.cons.injEq] at e
        rw [←e.1];exact proof
      simp [known]
    have ne : x'.contents.length ≠ 1 := by simpa [eqval,size] using single
    refine ⟨{rows with total := core.num.Usize.saturating_add rows.total n},
      ?_,⟨rfl,rfl,rfl⟩,h.merge (view := rows.only) (ys := x'.contents)
      (size ▸ fit) plus ?_ (fun _ => rfl)⟩
    · simp [counts.Rows.include,run,lift,single]
    intro y eq
    exact (ne (by simp [eq])).elim

end

/-! Exactly a singleton list adds a layer at the end of a bundle. -/

section

variable {a : Point}

variable {x : Pat}

variable {view : counts.View} {rows : counts.Rows} {price : Nat} {xs : List Known} {list : Bool}
  {b : raw.Bundle}

def encloseKnown (list : Bool) (xs : List Known) := if list then Known.list xs else packed xs

theorem packedMany (xs : List Known) (ne : xs.length ≠ 1) :
    packed xs = .seq xs := by
  rcases xs with _|⟨a,_|⟨b,xs⟩⟩ <;> first | rfl | contradiction

theorem Totals.finish (h : Totals rows xs price) (room : price < Usize.max) :
    ∃ view, counts.Rows.finish rows = .ok view ∧
      Account view (encloseKnown rows.list xs) (price+1) := by
  by_cases k : xs.length = 1
  · have one : rows.total = 1#usize := UScalar.eq_of_val_eq (by rw [h.total,k];rfl)
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp k
    have item := h.single _ rfl
    cases l : rows.list with
    | false =>
      exact ⟨rows.only,by simp [counts.Rows.finish,one,l],item.weaken (by omega)⟩
    | true =>
      have bound := item.layers
      have inc : (core.num.Usize.saturating_add rows.only.lists 1#usize).val =
          rows.only.lists.val+1 := add_val _ _ (by simp;omega)
      refine ⟨⟨rows.only.base,core.num.Usize.saturating_add rows.only.lists 1#usize⟩,
        by simp [counts.Rows.finish,one,l,lift],.one item.valid inc,
        item.base.trans (by omega),?_⟩
      simp only [inc];omega
  have ne : rows.total ≠ 1#usize := by simp [h.total,k]
  refine ⟨⟨rows.total,0#usize⟩,by simp [counts.Rows.finish,bne_iff_ne,ne],?_,
    h.total.le.trans (h.width.trans (by omega)),by simp⟩
  rw [encloseKnown,packedMany xs k]
  split
  · exact .list k h.total
  exact .sequence k h.total

end

end RustM3.Driver
