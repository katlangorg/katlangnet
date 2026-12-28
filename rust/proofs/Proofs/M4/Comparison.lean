import Proofs.M4.Gating
import Relations.M4.RoundView

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {f : Decode} {g h : graph.Graph} {x y : Facts} {ks : List Key}
variable {r : Reading} {values : List Answer}

theorem extend (valid : Matches f g ks values x) (stable : Continues f g h) :
    Matches f h ks values x := by
  intro j k atJ
  obtain ⟨a,atA,ok⟩ := valid j k atJ
  exact ⟨a,atA,stable a _ ok⟩

theorem point (record : Matches f g ks (ks.map (cell r)) x) (k : Key) (found : k ∈ ks) :
    ∃ a, cell r k = some a ∧ Encodes f g a (x.get k.val) := by
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp found
  obtain ⟨a,atA,ok⟩ := record j k atJ
  exact ⟨a,by simpa [atJ] using atA,ok⟩

theorem derived (record : Matches f g ks (ks.map (cell r)) x) :
    ∀ k ∈ ks, liftsAt r k = !acceptsZero (x.get k.val).patterns := by
  intro k found
  obtain ⟨a,read,_,ok⟩ := point record k found
  simpa [liftsAt,read] using ok

def Faithful (f : Decode) (g : graph.Graph) : Prop :=
  ∀ a b p q, Encodes f g a p → Encodes f g b q →
    signature.shapes.same g a b = .ok (p == q)

theorem agree (law : Faithful f g) {v : Slice Answer} {it : Cursor Key}
    (tail : Rest it.iter ks) (room : it.count.val + ks.length ≤ Usize.max)
    (ok : valid r ks) (record : Matches f g ks (ks.map (cell r)) x)
    (other : Matches f g ks (v.val.drop it.count.val) y) :
    signature.rounds.Reading.equal_loop it r g v =
      .ok (sameState (ks.map UScalar.val) x y) := by
  induction ks generalizing it with
  | nil =>
    rw [signature.rounds.Reading.equal_loop,last tail,bind_ok]
    rfl
  | cons k ks ih =>
    obtain ⟨j,step,next,pos⟩ := RustM4.advance tail room
    obtain ⟨a,read,here⟩ := point record k List.mem_cons_self
    obtain ⟨b,slot,there⟩ := other 0 k rfl
    simp [List.getElem?_drop] at slot
    have same : signature.shapes.same g b a = .ok (x.get k.val == y.get k.val) := by
      rw [law b a _ _ there here]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact eq_comm
    have localCells : Matches f g ks (ks.map (cell r)) x := by
      intro p u atP
      exact record (p+1) u atP
    have slots : Matches f g ks (v.val.drop j.count.val) y := by
      intro p u atP
      obtain ⟨z,atZ,m⟩ := other (p+1) u atP
      exact ⟨z,by simpa [List.getElem?_drop,pos,Nat.add_assoc,Nat.add_comm 1] using atZ,m⟩
    have more := ih next (by simp only [List.length_cons] at room;omega) (drop_first ok rfl)
      localCells slots
    rw [signature.rounds.Reading.equal_loop,step,bind_ok]
    unfold sameState at more ⊢
    cases eq : x.get k.val == y.get k.val <;>
      simp [fetch,slot,get (ok k List.mem_cons_self),read,same,eq,more]

theorem compared {keys : Slice Key} {v : Values} (law : Faithful f g)
    (ok : valid r keys.val) (record : Matches f g keys.val (keys.val.map (cell r)) x)
    (other : Matches f g keys.val v.val y) :
    signature.rounds.Reading.equal r g keys (alloc.vec.Vec.deref v) =
      .ok (sameState (keys.val.map UScalar.val) x y) := by
  let it : Cursor Key := ⟨⟨keys,0⟩,0#usize⟩
  have rest : Rest it.iter keys.val := by simp [Rest,it]
  have run := agree (v := alloc.vec.Vec.deref v) law rest (by simp [it]) ok record
    (y := y) (by simpa [it] using other)
  simpa [signature.rounds.Reading.equal,it,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run

end RustM4.Rounds
