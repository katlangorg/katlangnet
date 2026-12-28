import Proofs.M4.SheetLeaf
import Proofs.Elaboration

/-! A parameter selection in the M2 fragment has two independent
descriptions. The graph lookup compares interned names. The source
lookup compares the text at the two identifier spans. A common order of
binders makes their first matching positions coincide. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

variable {t : Text} {g : graph.Graph} {s : Span} {n : graph.Name}

private theorem codes {xs : List U16} (ascii : Ascii xs) :
    xs.map UScalar.val = (spelling xs).toList.map Char.toNat :=
  (ascii_word_eq ascii _).mpr rfl

theorem Word.equal {k : graph.Name} {u : Span} (keys : Words.Identifies g.names)
    (x : Word t g n s) (y : Word t g k u) (hs : NameAt t s) (hu : NameAt t u) :
    n = k ↔ ident t s = ident t u := by
  rw [keys _ _ _ _ x y]
  have atS : Words.SourceWord t s = .text (unitsAt t s) := by
    simp only [Words.SourceWord,unitsAt,List.drop_take]
  have atU : Words.SourceWord t u = .text (unitsAt t u) := by
    simp only [Words.SourceWord,unitsAt,List.drop_take]
  rw [atS,atU,Words.Word.text.injEq,ident,ident,← ascii_word_eq hs.ascii,
    ← codes hu.ascii,List.map_inj_right (fun _ _ => UScalar.eq_of_val_eq)]

private theorem locate (keys : Words.Identifies g.names) (word : Word t g n s)
    (valid : NameAt t s) {ps ws} (pairs : List.Forall₂ (Binder t g) ps ws)
    (well : Elab.WellNamed t ws) (hit : ident t s ∈ names t ws)
    {it : Cursor graph.Pattern} (rest : Rest it.iter ps)
    (room : it.count.val + ps.length ≤ Usize.max) {index : Usize}
    (atIndex : index.val = it.count.val + (names t ws).idxOf (ident t s)) :
    projection.binding_loop it n = .ok (some index) := by
  induction pairs generalizing it with
  | nil => simp [names] at hit
  | @cons p w xs ys one _ ih =>
    obtain ⟨j,get,after,step⟩ := RustM4.advance (it := it) rest room
    obtain ⟨b,kind,_,spellingAt,_⟩ := one
    have same := Word.equal keys spellingAt word (well w (by simp)) valid
    rw [projection.binding_loop,get,bind_ok,uncurry_apply_pair]
    by_cases found : ident t w.name = ident t s
    · have eq : index = it.count := UScalar.eq_of_val_eq (by simpa [names,found] using atIndex)
      simp [kind,same.mpr found,eq]
    · have later : ident t s ∈ names t ys := by
        simpa [names,Ne.symm found] using hit
      have count : index.val = j.count.val + (names t ys).idxOf (ident t s) := by
        simpa [names,found,Ne.symm found,step,Nat.add_assoc,Nat.add_comm 1] using atIndex
      have next := ih (fun q mem => well q (by simp [mem])) later after
        (by simp only [List.length_cons] at room;omega) count
      simp [kind,mt same.mp found,next]

theorem selected {ps : Vec graph.Pattern} {ws index}
    (keys : Words.Identifies g.names) (word : Word t g n s)
    (valid : NameAt t s) (pairs : List.Forall₂ (Binder t g) ps.val ws)
    (well : Elab.WellNamed t ws) (hit : ident t s ∈ names t ws)
    (atIndex : (index : Usize).val = (names t ws).idxOf (ident t s)) :
    projection.binding_loop ⟨⟨alloc.vec.Vec.deref ps,0⟩,0#usize⟩ n = .ok (some index) :=
  locate keys word valid pairs well hit (by simp [Rest])
    (by simp) (by simpa using atIndex)

end RustM4.Sheet
