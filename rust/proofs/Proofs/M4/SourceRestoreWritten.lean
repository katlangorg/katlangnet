import Proofs.M4.Index
import Relations.M4.SourceImage

/-! A clause that resumes loading first refills the cache from the
sources of the earlier loads. The scan writes one slot for each completed
source whose URL the table knows. It passes over an unknown URL and an
index past the end. Nothing here excludes two sources with the same slot,
and then the last one keeps it. No write empties a slot, so a completed
source leaves its slot occupied, though perhaps by another unit. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.acquire modules.source

namespace SourceRestoreWritten

private def Filled (v : Vec (Option graph.Unit)) (n : Nat) : Prop :=
  ∃ u, v.val[n]? = some (some u)

/-- Reading `s` writes slot `n`, provided that the slot exists. -/
private def Writes (table : scope.Index Target) (n : Nat) (s : Source) : Prop :=
  s.completed = true ∧ ∃ t, Ownership.Entry table s.url 0#usize t ∧ t.index.val = n

/-- Before each read the slot is filled or an unread source still writes it.
At the end nothing is unread. -/
private theorem scanned {table : scope.Index Target} (ok : Ownership.Aligned table) {n : Nat}
    {it : Cursor Source} {xs : List Source} (tail : Rest it.iter xs)
    (len : it.count.val + xs.length ≤ Usize.max) {v w : Vec (Option graph.Unit)}
    (low : n < v.val.length) (due : Filled v n ∨ ∃ s ∈ xs, Writes table n s) :
    Loader.restore_loop it table v = .ok w → Filled w n := by
  induction xs generalizing it v with
  | nil =>
    rw [Loader.restore_loop,last tail,bind_ok]
    intro run
    cases Result.ok_injective run
    exact due.resolve_right (by simp)
  | cons x xs ih =>
    obtain ⟨j,step,next,count⟩ := advance tail len
    have fits : j.count.val + xs.length ≤ Usize.max := by
      rw [List.length_cons] at len
      omega
    have pass (other : ¬Writes table n x) : Filled v n ∨ ∃ s ∈ xs, Writes table n s := by
      rcases due with slot|⟨s,mem,write⟩
      · exact .inl slot
      rcases List.mem_cons.mp mem with rfl|later
      · exact (other write).elim
      · exact .inr ⟨s,later,write⟩
    rw [Loader.restore_loop,step,bind_ok]
    simp only [uncurry_apply_pair]
    cases done : x.completed with
    | false => exact ih next fits low (pass fun h => nomatch done.symm.trans h.1)
    | true =>
      obtain ⟨o,get,spec⟩ := Ownership.indexed ok x.url 0#usize
      simp only [get,bind_ok,ite_true]
      cases o with
      | none => exact ih next fits low (pass fun ⟨_,t,key,_⟩ => nomatch (spec t).mpr key)
      | some target =>
        have unique : Writes table n x → target.index.val = n := by
          rintro ⟨_,t,key,eq⟩
          cases Option.some.inj ((spec t).mpr key)
          exact eq
        have access := RustM3.update v target.index
        simp only [alloc.vec.Vec.deref_mut] at access
        simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,access]
        cases slot : v.val[target.index.val]? with
        | none =>
          simp only [RustM3.Slots.untouched]
          refine ih next fits low (pass fun h => ?_)
          rw [unique h] at slot
          exact absurd low (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp slot))
        | some _ =>
          refine ih (v := RustM3.write v target.index (some _)) next fits
            (by simpa [RustM3.write_val] using low) ?_
          by_cases same : target.index.val = n
          · exact .inl ⟨_,by rw [←same]; exact RustM3.Arena.written slot _⟩
          · exact (pass (mt unique same)).imp_left fun ⟨u,read⟩ =>
              ⟨u,(RustM3.Arena.untouched _ _ _ _ (Ne.symm same)).trans read⟩

end SourceRestoreWritten

open SourceRestoreWritten in
/-- The unit left in the slot need not be `u`. A later completed source
with the same target replaces it. -/
theorem source_restore_written {l k : Loader} {state : Modules} {owner : graph.Unit}
    {u : graph.Unit} {s : Source} {t : Target}
    (ok : Ownership.Aligned l.targets)
    (call : Loader.restore l state owner = .ok k)
    (read : SourceImage.Recorded state u s) (done : s.completed = true)
    (hit : Ownership.Entry l.targets s.url 0#usize t)
    (low : t.index.val < l.cached.val.length) :
    ∃ v, k.cached.val[t.index.val]? = some (some v) := by
  obtain ⟨_,start,call⟩ := returned call
  cases Result.ok_injective start
  obtain ⟨_,start,call⟩ := returned call
  cases Result.ok_injective start
  obtain ⟨_,scan,call⟩ := returned call
  cases Result.ok_injective call
  exact scanned ok (xs := state.sources.val) (by simp [Rest]) (by simp) low
    (.inr ⟨s,List.mem_of_getElem? read.2,done,t,hit,rfl⟩) scan

end RustM4.Clauses
