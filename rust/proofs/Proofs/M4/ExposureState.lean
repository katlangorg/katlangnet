import Proofs.M4.ExposureExample
import Proofs.M4.Parents

/-! Construct a nonempty work list and both real indices. The only
pending item is the use of p at the binding site in B. -/

namespace RustM4.Access.Judgment.Witness

open Aeneas.Std katlang_kernel Ownership RustM2

theorem single (a b : Usize) {α : Type} (x : α) :
    ∃ t : scope.Index α, Ownership.Aligned t ∧ t.entries.val.length = 1 ∧
      ∀ i j y, Entry t i j y ↔ i = a ∧ j = b ∧ y = x := by
  obtain ⟨t,_,valid,blank,absent⟩ := Ownership.empty α
  obtain ⟨fresh,k,_,index,new,added⟩ := insert valid a b x (by rw [blank];simp;have := room;omega)
  have yes : fresh = true := new.mpr (by rintro ⟨z,h⟩;cases (absent a b z).mpr h)
  subst fresh
  obtain ⟨size,lookup⟩ := added
  refine ⟨k,index,by simp [size,blank],?_⟩
  intro i j y
  rw [lookup,←absent i j y]
  simp

private theorem owners : Tree table pathsAt := by
  have zero : Chain table (some 0#usize) [some 0#usize] :=
    .next (l := ⟨none,false⟩) (by simp [table]) .endAt
  have one : Chain table (some 1#usize) [some 1#usize,some 0#usize] :=
    .next (l := ⟨some 0#usize,false⟩) (by simp [table]) zero
  intro i lt
  simp [table] at lt
  have either : i = 0#usize ∨ i = 1#usize := by simp [eqval];omega
  rcases either with rfl|rfl
  · exact ⟨zero,by simp [pathsAt];have := room;omega⟩
  exact ⟨one,by simp [pathsAt];have := room;omega⟩

def Words (t : Map) := ∀ n k, Known t n k ↔ n = binding ∧ k = 0#usize

theorem words : ∃ t : Map, Ownership.Aligned t ∧ Words t := by
  obtain ⟨t,aligned,_,entries⟩ := single 0#usize 7#usize 0#usize
  refine ⟨t,aligned,?_⟩
  rintro ⟨n,i⟩ k
  rw [Known,entries]
  simp [binding]
  grind

theorem routed {codes : Map} (dict : Words codes) : Routed (one codes).network := by
  refine ⟨owners,by simp [one],?_,?_,?_,?_⟩
  · intro i p read
    rcases casesAt codes i p read with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      simp [top,params,ValidFilter,one,table]
  · intro i j edge
    exact (isolated edge).elim
  · intro i n seed
    obtain ⟨_,rfl⟩ := seeds.mp seed
    exact ⟨_,(dict _ _).mpr ⟨rfl,rfl⟩⟩
  · intro a b k x y
    exact ((dict a k).mp x).1.trans ((dict b k).mp y).1.symm

def meter (maxWork : Usize) : budget.Meter :=
  ⟨0#usize,0#usize,0#usize,2#usize,maxWork,0#usize,0#usize,16#usize,none,none⟩

theorem pending (maxWork : Usize) :
    ∃ codes f, Routed (one codes).network ∧ Frontier (one codes).network f [(1#usize,binding)] ∧
      f.clock = meter maxWork := by
  obtain ⟨codes,aligned,wordsAt⟩ := words
  obtain ⟨seen,index,length,contains⟩ := single 1#usize 0#usize ()
  obtain ⟨empty,_,nil⟩ := Stack.fresh Job
  obtain ⟨jobs,_,work⟩ := nil.push (1#usize,binding) (by simp;have := room;omega)
  let slots : Vec Port := alloc.vec.Vec.from [top,params] (by simp;have := room;omega)
  let f : Flow := ⟨table,slots,alloc.vec.Vec.new _,alloc.vec.Vec.new _,codes,
    seen,codes,seen,jobs,meter maxWork⟩
  have stored : f.sets.val = (one codes).network.ports := by simp [f,slots,one]
  refine ⟨codes,f,routed wordsAt,?_,rfl⟩
  refine ⟨⟨⟨rfl,rfl,rfl,aligned,index,?_,?_,?_,?_,?_,?_⟩,work,?_,?_⟩,?_,?_⟩
  · exact fun i p read => ⟨p,by rwa [stored],rfl,rfl⟩
  · intro i p read
    rw [stored] at read
    rcases casesAt codes i p read with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [f,length,top,params]
  · intro i n k hit
    obtain ⟨rfl,rfl⟩ := (wordsAt n k).mp hit
    rw [stored,seeds]
    change Entry seen i _ () ↔ _
    simp [contains]
  · rw [stored]
    exact fun _ _ h => .seed h
  · simp [f,meter,length]
  · simp [f,meter,length]
  · simp [f,meter]
  · intro i n h
    rw [stored,seeds]
    simpa using h
  · rw [stored]
    exact fun _ _ h => h
  intro i n _
  exact .inr (fun _ edge _ => (isolated edge).elim)

end RustM4.Access.Judgment.Witness
