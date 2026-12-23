import Proofs.Tags
import Proofs.LinePolicy

/-! Relating a significant-token index to the original token stream.
A bad unit can fill a hole once. Comments are never placeholders, but a
comment must not erase the last bad token that precedes it. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer RustM2

def project (e : layout.Entry) := (e.raw.val, e.bad.map UScalar.val, e.faults.val)

abbrev Entries := alloc.vec.Vec layout.Entry

def entry (i : Usize) (b : Option Usize) (f : Usize) (xs : Entries) : layout.Entry :=
  ⟨i,b,f,xs.len,xs.len,.None⟩

theorem isSkipped (t : Token) : layout.skipped t = .ok (skipped t) := by
  cases t with
  | mk k _ _ _ _ _ => cases k <;> rfl

private theorem nextFault (t : Token) (f : Usize) (lt : f.val < Usize.max) :
    ∃ g, (if core.option.Option.is_some t.fault then Result.ok (core.num.Usize.saturating_add f 1#usize)
      else .ok f) = .ok g ∧ g.val = f.val + countFault t := by
  have add := add_val f 1#usize (by simpa using lt)
  unfold countFault
  cases t.fault <;> simp [core.option.Option.is_some,add]

inductive Pending : Nat → List layout.Entry → Prop where
  | nil {i} : Pending i []
  | cons {i e es} : e.barrier.val = i → e.run_end.val = i → e.head = .None →
      Pending (i+1) es → Pending i (e::es)

private theorem viewLoop (ts : List Token) (it : Iter Token) (rest : Rest it ts)
    (xs : Entries) (b : Option Usize) (f i : Usize) (index : i.val + ts.length ≤ Usize.max)
    (faults : f.val ≤ i.val) (room : xs.val.length ≤ i.val) :
    ∃ v ys, layout.visible_loop it xs b f i = .ok v ∧ v.val = xs.val ++ ys ∧
      View ts i.val (b.map UScalar.val) f.val (ys.map project) ∧ Pending xs.val.length ys := by
  induction ts generalizing xs b f i it with
  | nil =>
    rw [layout.visible_loop,exhausted rest]
    exact ⟨xs,[],by simp,by simp,.done,.nil⟩
  | cons t ts ih =>
    rw [List.length_cons] at index
    obtain ⟨j,get,r⟩ := more rest
    obtain ⟨g,fault,gv⟩ := nextFault t f (by omega)
    rw [layout.visible_loop,get]
    simp at fault
    have le : countFault t ≤ 1 := by unfold countFault;cases t.fault <;> simp
    let k := core.num.Usize.saturating_add i 1#usize
    have kv : k.val = i.val+1 := by
      unfold k; rw [add_val _ _ (by simp;omega)]; simp

    have next : k.val + ts.length ≤ Usize.max := by omega
    have le' : g.val ≤ k.val := by omega
    by_cases trivia : skipped t = true
    · let prev := if t.kind = .Bad then some i else b
      have pv : prev.map UScalar.val = badBefore t i.val (b.map UScalar.val) := by
        cases t with
        | mk kind s l c p f =>
          cases kind <;> simp [prev,badBefore]
      obtain ⟨v,ys,run,out,spec,fresh⟩ := ih j r xs prev g k next le' (by omega)
      rw [kv,pv,gv] at spec
      refine ⟨v,ys,?_,out,.skip trivia spec,fresh⟩
      by_cases bad : t.kind = .Bad <;>
        simpa [fault,sameKind,bad,isSkipped,trivia,lift,prev,k] using run
    have keep : skipped t = false := Bool.eq_false_iff.mpr trivia
    have good : t.kind ≠ .Bad := by intro eq; simp [skipped,eq] at trivia
    obtain ⟨xs',append,out⟩ := push xs (entry i b g xs) (by omega)
    have room' : xs'.val.length ≤ k.val := by simp [out,kv,room]
    obtain ⟨v,ys,run,final,spec,fresh⟩ := ih j r xs' none g k next le' room'
    rw [kv,gv] at spec
    refine ⟨v,entry i b g xs :: ys,?_,by simp [final,out],?_,?_⟩
    · simp [entry] at append
      simpa [fault,sameKind,good,isSkipped,keep,lift,k,append] using run
    · simp only [List.map_cons,project,entry,gv]
      exact .keep keep spec
    · refine .cons (by simp [entry]) (by simp [entry]) rfl ?_
      simpa [out] using fresh

theorem visible (ts : Slice Token) :
    ∃ v, layout.visible ts = .ok v ∧ View ts.val 0 none 0 (v.val.map project) ∧
      Pending 0 v.val := by
  obtain ⟨v,ys,run,out,spec,fresh⟩ := viewLoop ts.val _ (rest_start ts)
    (alloc.vec.Vec.new _) none 0#usize 0#usize (by simp) (by simp) (by simp)
  refine ⟨v,?_,?_,?_⟩
  · simpa only [layout.visible,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok] using run
  · simpa [out] using spec
  · simpa [out] using fresh

end RustM3.Layout
