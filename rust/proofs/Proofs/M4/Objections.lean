import Relations.M4.Objections
import Proofs.M4.DistinctMask
import Proofs.M4.Outlook

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {a b : Assignment} {ks : List Key} {v w : Marking} {xs : List Nat}
variable {s : Reading} {o : Outlook} {links : Slice Key}

theorem count_support (old : Marks b (classOf xs) 0 ks)
    (now : Marks a (classOf (pick ks v)) 0 ks) (seen : Accounts s (o.meaning v) ks)
    (vec : links.val = ks) :
    signature.search.Assignment.counterfactual a links s b = .ok (grade ks o.meaning xs v) := by
  subst ks
  let it : Cursor Key := ⟨⟨links,0⟩,0#usize⟩
  have rest : Rest it.iter links.val := by simp [Rest,it]
  have room : it.count.val + links.val.length ≤ Usize.max := by simp [it]
  simpa [grade,signature.search.Assignment.counterfactual,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,it] using
    counter rest room seen now old false

theorem label (check : Checked o ks) (distinct : ks.Nodup) (before : Marks b (classOf xs) 0 ks)
    (closed : Complete a.values.val) (len : a.values.val.length = ks.length)
    (computed : o.computed a s) (vec : links.val = ks) :
    ∃ value, signature.search.Assignment.counterfactual a links s b = .ok value ∧
      ∀ v, Extends a.values.val v → grade ks o.meaning xs v = value := by
  have get (v : Marking) (fit : Extends a.values.val v) :=
    count_support (o := o) before (marked_as distinct closed len fit)
      (check.atClass computed v fit) vec
  obtain ⟨v,fits⟩ := extend a
  exact ⟨_,get v fits,fun w h => Result.ok_injective ((get w h).symm.trans (get v fits))⟩

end RustM4.Support
