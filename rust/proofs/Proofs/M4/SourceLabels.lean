import Proofs.M4.SourceSequence
import Proofs.M4.AssignedConflict

/-! When there are no repeated identities the kernel does not allocate
the comparison table. The inventory still needs labels denoting exactly
equal fields. Use an earlier address of the same sort to name each
class. A new class can use its own address, even at full capacity. -/

namespace RustM4.SourceAdmission.Labels

open Aeneas.Std katlang_kernel Written.Keys

abbrev Domain := Usize → Usize → Prop

def Agree (P : Domain) (l m : Written.Keys.Labels) :=
  ∀ t i, P t i → l t i = m t i

def Fixed (g : graph.Graph) (a : Slice host.Access) (P : Domain) (t i : Usize) :=
  ∀ l m, Agree P l m → description g a l t i = description g a m t i

def Coded (g : graph.Graph) (a : Slice host.Access) (P : Domain) :=
  (∀ t i, P t i → Fixed g a P t i) ∧
  ∃ l : Written.Keys.Labels, (∀ t i, P t i → P t (l t i)) ∧
    ∀ t i j, P t i → P t j → (l t i = l t j ↔ description g a l t i = description g a l t j)

def add (P : Domain) (t i : Usize) : Domain :=
  fun u j => P u j ∨ u = t ∧ j = i

variable {g : graph.Graph} {a : Slice host.Access} {P Q : Domain} {t i : Usize}

theorem Fixed.more (stable : Fixed g a P t i) (le : ∀ u j, P u j → Q u j) :
    Fixed g a Q t i :=
  fun l m same => stable l m (fun u j h => same u j (le u j h))

theorem Coded.change (code : Coded g a P) (same : ∀ u j, Q u j ↔ P u j) : Coded g a Q := by
  have eq : Q = P := funext fun u => funext fun j => propext (same u j)
  rwa [eq]

theorem Coded.extend (code : Coded g a P) (fixed : Fixed g a P t i) :
    Coded g a (add P t i) := by
  by_cases old : P t i
  · apply code.change
    intro u j
    exact ⟨fun h => h.elim id fun ⟨rfl,rfl⟩ => old,Or.inl⟩
  obtain ⟨before,l,names,keys⟩ := code
  have pick : ∃ v, add P t i t v ∧
      ∀ j, P t j → (v = l t j ↔ description g a l t i = description g a l t j) := by
    by_cases found : ∃ k, P t k ∧ description g a l t i = description g a l t k
    · obtain ⟨k,used,same⟩ := found
      exact ⟨l t k,.inl (names t k used),fun j h => by rw [same,keys t k j used h]⟩
    refine ⟨i,.inr ⟨rfl,rfl⟩,fun j h => ⟨?_,?_⟩⟩
    · intro e
      exact (old (e.symm ▸ names t j h)).elim
    intro e
    exact (found ⟨j,h,e⟩).elim
  obtain ⟨v,fits,chosen⟩ := pick
  let m := fun u j => if u = t ∧ j = i then v else l u j
  have fresh : m t i = v := by simp [m]
  have keep : Agree P l m := by
    intro u j used
    have ne : ¬(u = t ∧ j = i) := by rintro ⟨rfl,rfl⟩; exact old used
    simp [m,ne]
  have stable : ∀ u j, add P t i u j → Fixed g a P u j := by
    rintro u j (seen|⟨rfl,rfl⟩)
    · exact before u j seen
    exact fixed
  refine ⟨fun u j h => (stable u j h).more (fun _ _ => Or.inl),m,?_,?_⟩
  · rintro u j (seen|⟨rfl,rfl⟩)
    · rw [← keep u j seen]
      exact .inl (names u j seen)
    rwa [fresh]
  intro u j k left right
  rw [← stable u j left l m keep,← stable u k right l m keep]
  rcases left with seen|⟨rfl,rfl⟩
  · rw [← keep u j seen]
    rcases right with prev|⟨rfl,rfl⟩
    · rw [← keep u k prev]
      exact keys u j k seen prev
    rw [fresh,eq_comm,chosen _ seen,eq_comm]
  rw [fresh]
  rcases right with prev|⟨_,rfl⟩
  · rw [← keep _ _ prev]
    exact chosen _ prev
  simp [fresh]

end RustM4.SourceAdmission.Labels
