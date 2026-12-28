import Proofs.M4.Publish
import Relations.M4.MemberOrder

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

variable {g h k : graph.Graph} {i : graph.Instance} {xs ys : List graph.Member}

theorem Appends.refl (g : graph.Graph) (i : graph.Instance) : Appends g g i [] := by
  intro _ a read
  exact ⟨a,read,by simp⟩

theorem Appends.trans (a : Appends g h i xs) (b : Appends h k i ys) :
    Appends g k i (xs ++ ys) := by
  intro j u pr
  obtain ⟨v,q,s⟩ := a j u pr
  obtain ⟨w,r,t⟩ := b j v q
  exact ⟨w,r,by rw [t,s];by_cases eq : j = i <;> simp [eq]⟩

theorem Appends.empty {j : graph.Instance} (a : Appends g h i []) : Appends g h j [] := by
  simpa only [Appends,ite_self] using a

theorem declaredAt {p : graph.Property} {m a}
    (read : g.bodies.val[p.owner.val]? = some a) (add : Declares g h p m a) :
    Appends g h p.owner [m] := by
  intro j x seen
  by_cases ne : j = p.owner
  · subst j
    cases Option.some.inj (read.symm.trans seen)
    obtain ⟨v,got,entries⟩ := add.owner
    exact ⟨_,got,by rw [ite_eq_left rfl];exact entries⟩
  exact ⟨x,(add.other _ ne).trans seen,by simp [ne]⟩

theorem appended {p : graph.Property} {m}
    (owner : p.owner.val < g.bodies.val.length) (count : Counted g)
    (room : g.members.val.length < Usize.max) (run : graph.Graph.declare g p = .ok (m,h)) :
    Appends g h p.owner [m] ∧ m.val = g.members.val.length := by
  have read := List.getElem?_eq_getElem owner
  obtain ⟨k,u,save,done⟩ := declare (p := p) read room ((count _ _ read).trans_lt room)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans save))
  exact ⟨declaredAt read done,done.key⟩

theorem Classified.refl (g : graph.Graph) : Classified g g :=
  fun _ _ read _ => ⟨_,read,SameHead.refl _⟩

theorem Classified.trans (s : Classified g h) (t : Classified h k) : Classified g k := by
  intro i a read known
  obtain ⟨b,seen,old⟩ := s i a read known
  obtain ⟨c,last,after⟩ := t i b seen (by rwa [old.kind])
  exact ⟨c,last,old.trans after⟩

theorem Fresh.split {xs ys : List Nat} (h : Fresh g (xs ++ ys)) : Fresh g xs ∧ Fresh g ys :=
  ⟨fun _ m => h _ (List.mem_append_left _ m),fun _ m => h _ (List.mem_append_right _ m)⟩

theorem Fresh.later {xs ys : List Nat} (p : Fresh g ys) (q : Unchanged g h xs)
    (ne : ∀ j ∈ ys, j ∉ xs) : Fresh h ys := by
  intro j mem
  obtain ⟨a,read,kind,values⟩ := p j mem
  obtain ⟨i,rfl⟩ := address ((List.getElem?_eq_some_iff.mp read).choose.trans_le g.bodies.property)
  obtain ⟨b,found,keep⟩ := q i a read (ne _ mem)
  exact ⟨b,found,keep.kind.trans kind,by rw [keep.arms,values]⟩

theorem Fresh.classified {xs : List Nat} (p : Fresh g xs) (q : Unchanged g h xs) :
    Classified g h := by
  intro i a read ne
  apply q _ _ read
  intro mem
  obtain ⟨b,found,kind,_⟩ := p i.val mem
  cases Option.some.inj (read.symm.trans found)
  exact ne kind

end RustM4.Lowering
