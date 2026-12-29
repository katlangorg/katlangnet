import Proofs.M4.ItemLimits

/-! The two checked traversals have the same invariant. At position i,
either an error has already been retained or the accumulator equals the
entire written prefix of length i. No later slot clears a failure.
The length test rules out the invariant branch of each indexed read. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel RustM2

private def Checked {β : Type} (w : Slice β) :
    core.result.Result (Vec β) source.Limit → Prop
  | .Ok v => v.val = w.val
  | .Err e => e ≠ .Invariant

private def packed {β : Type} (v : Vec β) :
    Option source.Limit → core.result.Result (Vec β) source.Limit
  | none => .Ok v
  | some e => .Err e

private theorem zipped {α β : Type} (w : Slice β)
    (step : α → β → Result (core.result.Result β source.Limit))
    (ok : ∀ {p x y}, step p x = .ok (.Ok y) → y = x)
    (safe : ∀ {p x}, step p x ≠ .ok (.Err .Invariant))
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
    {a v : Vec β} {f final : Option source.Limit}
    (valid : f ≠ some .Invariant)
    (acc : f = none → a.val = w.val.take i.count.val)
    (run : loop i a f = .ok (v,final)) : Checked w (packed v final) := by
  induction xs generalizing i a f with
  | nil =>
    rw [stop _ _ _ rest] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    cases f with
    | none =>
      simpa [packed,Checked,show i.count.val = w.val.length from by simpa using width] using acc rfl
    | some e => simpa [packed,Checked] using valid
  | cons x xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := i) rest (width.trans_le w.property)
    simp only [List.length_cons] at width
    have lt : i.count.val < w.val.length := by omega
    have len : j.count.val + xs.length = w.val.length := by omega
    cases f with
    | some e =>
      rw [failed _ _ _ _ _ get] at run
      exact ih tail len valid (by simp) run
    | none =>
      rw [work _ _ _ _ _ get (List.getElem?_eq_getElem lt)] at run
      obtain ⟨r,check,run⟩ := returned run
      cases r with
      | Err e =>
        refine ih tail len ?_ (by simp) run
        intro h
        cases Option.some.inj h
        exact safe check
      | Ok item =>
        obtain ⟨a',put,run⟩ := returned run
        apply ih tail len valid _ run
        intro _
        have room : a.val.length < Usize.max := by
          simp [acc rfl]
          have := w.property
          omega
        rw [pushed room put,ok check,acc rfl,count,List.take_succ_eq_append_getElem lt]

private theorem parameters_checked {g id w result'} (h : projection.parameters g id w = .ok result') :
    Checked w result' := by
  rw [projection.parameters] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨actual,_,h⟩ := returned h
  simp only [bne_iff_ne,ne_eq,eqval,Slice.len_val,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
  split at h
  · cases Result.ok_injective h
    simp [Checked]
  next size =>
    obtain ⟨⟨result,failure⟩,run,h⟩ := returned h
    have done : packed result failure = result' := by
      cases failure <;> exact Result.ok_injective h
    rw [←done]
    refine zipped w projection.parameter parameter parameter_limit
      (fun i a f => projection.parameters_loop i w a f) ?_ ?_ ?_
      (i := ⟨⟨actual,0⟩,0#usize⟩) (rest_start _) (by simpa using size)
      (by simp) (by simp) run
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

theorem parameters {g id w v} (h : projection.parameters g id w = .ok (.Ok v)) :
    v.val = w.val :=
  parameters_checked h

theorem parameters_limit {g id w} : projection.parameters g id w ≠ .ok (.Err .Invariant) :=
  fun h => parameters_checked h rfl

private abbrev arguments (a : Analysis) (m : graph.Member) (w : Slice syntax.Argument)
    (i : Cursor graph.Node) (v : Vec syntax.Argument) (f : Option source.Limit) :=
  projection.supply_loop i a.deferred a.clause a.admission a.document a.program a.root a.region
    a.prelude a.scopes a.facts a.meter a.map a.selection a.provisional a.structural
    a.modules a.withheld a.reports a.rewrites a.exposure m w v f

private theorem supply_checked {a m rows w result'} (h : projection.supply a m rows w = .ok result') :
    Checked w result' := by
  rw [projection.supply] at h
  obtain ⟨actual,_,h⟩ := returned h
  simp only [bne_iff_ne,ne_eq,eqval,Slice.len_val,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
  split at h
  · cases Result.ok_injective h
    simp [Checked]
  next size =>
    obtain ⟨⟨result,failure⟩,run,h⟩ := returned h
    have done : packed result failure = result' := by
      cases failure <;> exact Result.ok_injective h
    rw [←done]
    refine zipped w (projection.slot a m) slot slot_limit
      (arguments a m w) ?_ ?_ ?_
      (i := ⟨⟨actual,0⟩,0#usize⟩) (rest_start _) (by simpa using size)
      (by simp) (by simp) run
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

theorem supply {a m rows w v} (h : projection.supply a m rows w = .ok (.Ok v)) :
    v.val = w.val :=
  supply_checked h

theorem supply_limit {a m rows w} : projection.supply a m rows w ≠ .ok (.Err .Invariant) :=
  fun h => supply_checked h rfl

end RustM4.Items
