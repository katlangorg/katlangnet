import Relations.M4.Propagation
import Proofs.M4.FixedGain
import Proofs.M4.Stack

/-! All unvisited premise occurrences contribute to the count.
A newly established key moves its whole contribution to the work stack. -/

namespace RustM4.Propagation

open Aeneas.Std katlang_kernel «structure» gain RustM2

variable {g : Net} {e : Evidence} {ps cs todo : List Usize} {k i : Usize}

structure Queue (g : Net) (e : Evidence) (ps cs : List Usize) : Prop where
  stack : Stack e.ready ps
  ready : ∀ j ∈ ps, g.node j
  unique : cs.Nodup
  room : ps.length + cs.length ≤ Usize.max
  slots : ∀ j, g.node j → ∃ c, e.claims.val[j.val]? = some c ∧
    c.dependents.val = g.wires j ∧ (c.fixed = true ↔ j ∉ cs)
  initial : ∀ j, g.seed j → j ∉ cs
  sound : ∀ j, g.node j → j ∉ cs → Follows g j

def Counters (g : Net) (e : Evidence) (ps cs todo : List Usize) : Prop :=
  ∀ a j, g.dest a = some j → ∃ r, e.reasons.val[a.val]? = some r ∧ r.claim = j ∧
    r.remaining.val = todo.count a + credits g ps cs a ∧ (r.remaining.val = 0 → j ∉ cs)

structure State (g : Net) (e : Evidence) (ps cs todo : List Usize) : Prop
    extends Queue g e ps cs where
  counters : Counters g e ps cs todo

theorem Queue.follows (q : Queue g e ps cs) (edge : g.dest i = some k)
    (noneLeft : credits g ps cs i = 0) : Follows g k := by
  intro p h
  apply h.2 i k edge
  intro b read
  have cold : b ∉ cs := by
    intro mem
    have dep : i ∈ cs.flatMap g.wires := List.mem_flatMap.mpr ⟨b,mem,read⟩
    have pos := List.count_pos_iff.mpr dep
    unfold credits at noneLeft
    omega
  exact q.sound b (g.inputs read).1 cold p h

theorem State.answer (s : State g e [] cs []) (key : g.node k) :
    Holds e k ↔ Follows g k := by
  obtain ⟨c,get,_,bit⟩ := s.slots k key
  have eq : Holds e k ↔ k ∉ cs := by simp [Holds,get,bit]
  rw [eq]
  refine ⟨s.sound k key,fun deriv => deriv (fun j => j ∉ cs) ⟨s.initial,?_⟩⟩
  intro a j dest fired
  obtain ⟨r,_,_,n,ok⟩ := s.counters a j dest
  apply ok
  have zero : (cs.flatMap g.wires).count a = 0 := by
    rw [List.count_eq_zero]
    intro h
    obtain ⟨b,cold,occurs⟩ := List.mem_flatMap.mp h
    exact fired b occurs cold
  simp [n,credits,zero]

theorem Keeps.chain {a b c : Evidence} (l : Keeps a b) (r : Keeps b c) : Keeps a c :=
  ⟨r.1.trans l.1,r.2.1.trans l.2.1,r.2.2.1.trans l.2.2.1,r.2.2.2.1.trans l.2.2.2.1,
    r.2.2.2.2.trans l.2.2.2.2⟩

/-- Moving a previously cold key to the stack transfers all its
multiplicities, even when the new key supports several reasons. -/
theorem transfer (mem : k ∈ cs) (g : Net) (ps : List Usize) (i : Usize) :
    credits g (k::ps) (cs.erase k) i = credits g ps cs i := by
  have perm : (cs.flatMap g.wires).Perm ((k::cs.erase k).flatMap g.wires) :=
    (List.perm_cons_erase mem).flatMap (fun _ _ => .refl _)
  have eq := perm.count_eq i
  simp only [credits,List.flatMap_cons,List.count_append] at eq ⊢
  omega

theorem Queue.establish (q : Queue g e ps cs) (node : g.node k) (proved : Follows g k) :
    ∃ z ps' cs', e.establish k = .ok z ∧ Queue g z ps' cs' ∧ Keeps e z ∧
      z.reasons = e.reasons ∧ ps'.length + cs'.length = ps.length + cs.length ∧
      (∀ a, credits g ps' cs' a = credits g ps cs a) ∧
      (∀ j, j ∈ cs' → j ∈ cs) ∧ k ∉ cs' := by
  obtain ⟨c,get,edges,bit⟩ := q.slots k node
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Claim)
      e.claims.slice k = .ok (e.claims.val[k.val]?,e.claims.slice.set_opt k) := RustM3.update _ _
  by_cases mem : k ∈ cs
  · have off : c.fixed = false := Bool.eq_false_iff.mpr (fun on => bit.mp on mem)
    have len := (List.perm_cons_erase mem).length_eq
    simp only [List.length_cons] at len
    obtain ⟨t,push,written⟩ := q.stack.push k (by have := q.room; omega)
    let z := {e with claims := RustM3.write e.claims k {c with fixed := true}, ready := t}
    refine ⟨z,k::ps,cs.erase k,?_,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,transfer mem g ps,
      fun j hj => (q.unique.mem_erase_iff.mp hj).2,?_⟩
    · simp [Evidence.establish,lift,alloc.vec.Vec.deref_mut,edit,get,off,push]
      rfl
    · refine ⟨written,?_,q.unique.erase k,?_,?_,?_,?_⟩
      · intro j h
        rcases List.mem_cons.mp h with rfl|prior
        · exact node
        exact q.ready j prior
      · simp only [List.length_cons]
        have := q.room
        omega
      · intro j hj
        have inside := (List.getElem?_eq_some_iff.mp get).choose
        by_cases same : k = j
        · subst j
          refine ⟨{c with fixed := true},?_,edges,?_⟩
          · simp [z,RustM3.write_val,inside]
          simp [q.unique.mem_erase_iff]
        · obtain ⟨b,atJ,row,prior⟩ := q.slots j hj
          refine ⟨b,?_,row,?_⟩
          · simpa only [z,RustM3.write_val,List.getElem?_set_ne (mt eqval.mpr same)] using atJ
          simp [q.unique.mem_erase_iff,Ne.symm same,prior]
      · exact fun j seed h => q.initial j seed (q.unique.mem_erase_iff.mp h).2
      · intro j present active
        by_cases same : j = k
        · exact same.symm ▸ proved
        exact q.sound j present (fun hj => active (q.unique.mem_erase_iff.mpr ⟨same,hj⟩))
    · simp only [List.length_cons]
      omega
    · simp [q.unique.mem_erase_iff]
  · have on := bit.mpr mem
    refine ⟨e,ps,cs,?_,q,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl,fun _ h => h,mem⟩
    simp [Evidence.establish,lift,alloc.vec.Vec.deref_mut,edit,get,on]
    have same : RustM3.write e.claims k c = e.claims := by
      apply alloc.vec.Vec.ext
      rw [RustM3.write_val]
      apply List.ext_getElem?
      intro i
      by_cases point : k.val = i
      · subst i
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose,get]
      exact List.getElem?_set_ne point
    change {e with claims := RustM3.write e.claims k c} = e
    rw [same]

end RustM4.Propagation
