import Proofs.M4.Items

/-! The two checked traversals have the same invariant. At position i,
either an error has already been retained or the accumulator equals the
entire written prefix of length i. No later slot clears a failure. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel RustM2

private theorem zipped {α β : Type} (w : Slice β)
    (step : α → β → Result (core.result.Result β source.Limit))
    (ok : ∀ {p x y}, step p x = .ok (.Ok y) → y = x)
    (loop : Cursor α → Vec β → Option source.Limit → Result (Vec β × Option source.Limit))
    (stop : ∀ i a f, Rest i.iter [] → loop i a f = .ok (a,f))
    (failed : ∀ i j x a e, core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) i = .ok (some (i.count,x),j) →
      loop i a (some e) = loop j a (some e))
    (work : ∀ i j x a y, core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) i = .ok (some (i.count,x),j) →
      w.val[i.count.val]? = some y →
      loop i a none = (do
        let r ← step x y
        match r with
        | .Ok item => do
            let a' ← alloc.vec.Vec.push a item
            loop j a' none
        | .Err e => loop j a (some e)))
    {xs : List α} {i : Cursor α} (rest : Rest i.iter xs)
    (width : i.count.val + xs.length = w.val.length)
    {a v : Vec β} {f : Option source.Limit}
    (acc : f = none → a.val = w.val.take i.count.val)
    (run : loop i a f = .ok (v,none)) : v.val = w.val := by
  induction xs generalizing i a f with
  | nil =>
    rw [stop _ _ _ rest] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simpa [show i.count.val = w.val.length from by simpa using width] using acc rfl
  | cons x xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := i) rest (width.trans_le w.property)
    simp only [List.length_cons] at width
    have lt : i.count.val < w.val.length := by omega
    have len : j.count.val + xs.length = w.val.length := by omega
    cases f with
    | some e =>
      rw [failed _ _ _ _ _ get] at run
      exact ih tail len (by simp) run
    | none =>
      rw [work _ _ _ _ _ get (List.getElem?_eq_getElem lt)] at run
      obtain ⟨r,check,run⟩ := returned run
      cases r with
      | Err => exact ih tail len (by simp) run
      | Ok item =>
        obtain ⟨a',put,run⟩ := returned run
        apply ih tail len _ run
        intro _
        have room : a.val.length < Usize.max := by
          simp [acc rfl]
          have := w.property
          omega
        rw [pushed room put,ok check,acc rfl,count,List.take_succ_eq_append_getElem lt]

theorem parameters {g id w v} (h : projection.parameters g id w = .ok (.Ok v)) :
    v.val = w.val := by
  rw [projection.parameters] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨actual,_,h⟩ := returned h
  simp only [bne_iff_ne,ne_eq,eqval,Slice.len_val,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
  split at h
  · simp at h
  next size =>
    obtain ⟨⟨result,failure⟩,run,h⟩ := returned h
    cases failure with
    | some => simp at h
    | none =>
      simp at h
      subst result
      refine zipped w projection.parameter parameter
        (fun i a f => projection.parameters_loop i w a f) ?_ ?_ ?_
        (i := ⟨⟨actual,0⟩,0#usize⟩) (rest_start _) (by simpa using size)
        (by simp) run
      · intro i a f tail
        rw [projection.parameters_loop,last tail,bind_ok]
        rfl
      · intro i j x a e get
        rw [projection.parameters_loop,get,bind_ok]
        rfl
      · intro i j x a y get atY
        rw [projection.parameters_loop,get,bind_ok]
        simp [core.option.Option.is_none,fetch,atY]
        congr 1
        funext response
        cases response <;> rfl

private abbrev arguments (a : Analysis) (m : graph.Member) (w : Slice syntax.Argument)
    (i : Cursor graph.Node) (v : Vec syntax.Argument) (f : Option source.Limit) :=
  projection.supply_loop i a.deferred a.clause a.admission a.document a.program a.root a.region
    a.prelude a.scopes a.facts a.meter a.map a.selection a.provisional a.structural
    a.modules a.withheld a.reports a.rewrites a.exposure m w v f

theorem supply {a m rows w v} (h : projection.supply a m rows w = .ok (.Ok v)) :
    v.val = w.val := by
  rw [projection.supply] at h
  obtain ⟨actual,_,h⟩ := returned h
  simp only [bne_iff_ne,ne_eq,eqval,Slice.len_val,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
  split at h
  · simp at h
  next size =>
    obtain ⟨⟨result,failure⟩,run,h⟩ := returned h
    cases failure with
    | some => simp at h
    | none =>
      simp at h
      subst result
      refine zipped w (projection.slot a m) slot (arguments a m w) ?_ ?_ ?_
        (i := ⟨⟨actual,0⟩,0#usize⟩) (rest_start _) (by simpa using size)
        (by simp) run
      · intro i acc f tail
        unfold arguments
        rw [projection.supply_loop,last tail,bind_ok]
        rfl
      · intro i j x acc e get
        unfold arguments
        rw [projection.supply_loop,get,bind_ok]
        rfl
      · intro i j x acc y get atY
        unfold arguments
        rw [projection.supply_loop,get,bind_ok]
        simp [core.option.Option.is_none,fetch,atY]
        congr 1
        funext response
        cases response <;> rfl

end RustM4.Items
