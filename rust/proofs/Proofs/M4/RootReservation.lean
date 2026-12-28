import Proofs.M4.Iteration
import Proofs.Unicode
import Relations.M4.Loading

/-! A configured aggregate can reject the root before it has any
syntax. Follow the empty recovery record through the actual constructor,
including its diagnostic sink, uncharged table and empty queue. -/

namespace RustM4.Route

open Aeneas.Std katlang_kernel RustM2

private theorem unloaded {g p n b o}
    (h : modules.unavailable g none p n = .ok (b,o)) :
    b = false ∧ o = n := by
  rw [modules.unavailable] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨w,start,h⟩ := returned h
  simp only [modules.Walk.new,walk.Pending.new,bind_ok] at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  rw [modules.unavailable_loop] at h
  simp [walk.Pending.pop] at h
  exact ⟨h.1,h.2.symm⟩

private structure Fresh (r : reports.Reports) (capacity : Usize) : Prop where
  count : r.count = 0#usize
  errors : r.errors = 0#usize
  blank : r.prefix.val = []
  dropped : r.dropped = none
  available : r.available.val = capacity.val

private structure Bare (a : Analysis) (capacity : Usize) : Prop where
  root : a.document.root = none
  tokens : a.document.tokens.val = []
  raw : a.document.diagnostics.count.val = 0
  rawErrors : a.document.diagnostics.errors.val = 0
  hidden : a.root = none
  idle : Loading.Skipped a.modules false
  uncharged : a.modules.aggregate.val = 0
  pending : a.modules.deferred.val = []
  unpublished : a.modules.published = false
  stopped : a.admission = none
  fresh : Fresh a.reports capacity
  noPass : a.selection.finished = false ∧ a.rewrites.complete = false ∧ a.exposure.complete = false

private theorem blank {d c n} (raw : diagnostics.Notices.new c = .ok d)
    (created : reports.Reports.new d = .ok n) : Fresh n c := by
  rw [diagnostics.Notices.new] at raw
  cases Result.ok_injective raw
  simp only [reports.Reports.new,lift,bind_ok] at created
  obtain ⟨_,_,created⟩ := returned created
  cases Result.ok_injective created
  exact ⟨rfl,rfl,rfl,rfl,by simp [RustM3.sub_val]⟩

private theorem incomplete {s r e}
    (sel : signature.Selection.empty = .ok s)
    (rwrt : rewrite.Rewrites.empty = .ok r)
    (exp : exposure.Exposure.withheld = .ok e) :
    s.finished = false ∧ r.complete = false ∧ e.complete = false := by
  rw [signature.Selection.empty] at sel
  rw [rewrite.Rewrites.empty] at rwrt
  rw [exposure.Exposure.withheld] at exp
  obtain ⟨_,_,sel⟩ := returned sel
  obtain ⟨_,_,sel⟩ := returned sel
  obtain ⟨_,_,sel⟩ := returned sel
  obtain ⟨_,_,sel⟩ := returned sel
  obtain ⟨_,_,rwrt⟩ := returned rwrt
  obtain ⟨_,_,rwrt⟩ := returned rwrt
  obtain ⟨_,_,rwrt⟩ := returned rwrt
  obtain ⟨_,_,rwrt⟩ := returned rwrt
  obtain ⟨_,_,exp⟩ := returned exp
  cases Result.ok_injective sel
  cases Result.ok_injective rwrt
  cases Result.ok_injective exp
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 3200000 in
private theorem bare {t p ops policy c d n l a x y}
    (empty : (t : Slice U16).val = [])
    (notices : diagnostics.Notices.new c = .ok n)
    (start : acquire t ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,d,none,n,none,none⟩
      p ops policy none = .ok l)
    (build : katlang_kernel.begin l = .ok (a,x,y)) : Bare a c := by
  rw [acquire] at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨⟨_,_⟩,_,start⟩ := returned start
  simp only [lower.root,bind_ok] at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨⟨_,_⟩,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨initial,created,start⟩ := returned start
  have fresh := blank notices created
  rw [diagnostics.Notices.new] at notices
  cases Result.ok_injective notices
  obtain ⟨_,_,start⟩ := returned start
  have flag : (0#usize != 0#usize) = false := by decide
  simp only [diagnostics.Notices.blocked,flag,bind_ok] at start
  obtain ⟨⟨m,_,_⟩,load,start⟩ := returned start
  obtain ⟨⟨_,_⟩,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at load
  obtain ⟨⟨_,_⟩,absent,loaded⟩ := returned load
  have flags := unloaded absent
  simp only [uncurry_apply_pair,flags.1,flags.2] at loaded
  cases Result.ok_injective loaded
  simp only [katlang_kernel.begin,Bool.false_eq_true,↓reduceIte,bind_ok,uncurry_apply_pair] at build
  obtain ⟨_,_,build⟩ := returned build
  obtain ⟨_,_,build⟩ := returned build
  obtain ⟨⟨_,_⟩,_,build⟩ := returned build
  obtain ⟨_,_,build⟩ := returned build
  obtain ⟨_,_,build⟩ := returned build
  obtain ⟨_,_,build⟩ := returned build
  obtain ⟨_,sel,build⟩ := returned build
  obtain ⟨_,rwrt,build⟩ := returned build
  obtain ⟨_,exp,build⟩ := returned build
  cases Result.ok_injective build
  exact ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,by simp [empty],rfl,rfl,rfl,fresh,
    incomplete sel rwrt exp⟩

private theorem record {r c v w} (prior : Fresh r c)
    (call : reports.Reports.error r .Loading none w = .ok v) :
    (v.count.val = 1 ∧ v.errors.val = 1) ∧
    v.prefix.val = (if c.val = 0 then [] else [⟨.Loading,none,w,.Error⟩]) ∧
    v.dropped = (if c.val = 0 then some .Error else none) := by
  have one : (core.num.Usize.saturating_add 0#usize 1#usize).val = 1 := by
    rw [RustM3.add_val _ _ (by have := RustM3.spaceForSource; simp; omega)]
    simp
  simp only [reports.Reports.error,reports.Reports.record,bind_ok,lift,↓reduceIte,
    prior.count,prior.errors] at call
  split at call
  · rename_i room
    have nonzero : c.val ≠ 0 := by
      simp [prior.blank,prior.available] at room
      omega
    obtain ⟨u,add,call⟩ := returned call
    cases Result.ok_injective call
    simp only [alloc.vec.Vec.push] at add
    split at add
    · cases Result.ok_injective add
      simp [nonzero,prior.blank,prior.dropped,one]
    simp at add
  · rename_i full
    have zero : c.val = 0 := by
      simp [prior.blank,prior.available] at full
      omega
    simp only [prior.dropped,core.option.Option.is_none] at call
    cases Result.ok_injective call
    simp [zero,prior.blank,one]

set_option maxHeartbeats 3200000 in
theorem refused_root {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (over : Loading.Over t inputs) : Loading.RootRefusal t cap inputs a := by
  obtain ⟨table,rfl,short,large⟩ := over
  have fits : Slice.len t ≤ lexer.MAX_SOURCE := by simpa [lexer.MAX_SOURCE] using short
  have excess : Slice.len t > table.limits.aggregate := by simpa using large
  simp only [with_modules,fits,excess,↓reduceIte,aggregate_refusal] at run
  obtain ⟨c,size,run⟩ := returned run
  have eq : c.val = 0 ↔ cap.val = 0 := by
    split at size
    · rename_i gt
      cases Result.ok_injective size
      simp [lexer.MAX_NOTICES] at gt ⊢
      omega
    cases Result.ok_injective size
    rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,notices,run⟩ := returned run
  obtain ⟨s,empty,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,build,run⟩ := returned run
  obtain ⟨_,reported,run⟩ := returned run
  cases Result.ok_injective run
  have nil : s.val = [] := by
    simp only [lift] at empty
    cases Result.ok_injective empty
    rfl
  have state := bare nil notices start build
  obtain ⟨counts,msg,drop⟩ := record state.fresh reported
  refine ⟨⟨table,rfl,short,large⟩,state.root,state.tokens,state.raw,state.rawErrors,state.hidden,
    state.noPass,state.idle,state.uncharged,state.pending,state.unpublished,state.stopped,counts,?_⟩
  intro u same
  cases Option.some.inj same
  simp only [msg,drop,eq,true_and]

end RustM4.Route
