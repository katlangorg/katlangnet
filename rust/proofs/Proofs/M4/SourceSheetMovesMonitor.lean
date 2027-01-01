import Proofs.M4.SourceSheetMovesAgenda

/-! The work stack may revisit a body or node. The same invariant
holds for the first visit and the fast return. -/

namespace RustM4.Sheet.SourceSheetMoves.Audit

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)
open Configured.SourceLocating (before)
open Access.Root
open reports.detection

variable {o : Opening} {q : Edited o} {a : Settled o} {n : graph.Node} {k : graph.Name}
  {id : graph.Instance} {d v : reports.Reports} {s u : State} {g : graph.Graph}

theorem note {i phase} (run : reports.Reports.import d phase g i = .ok v) : Same d v := by
  rw [reports.Reports.import] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact .refl _
  split at run
  · cases Result.ok_injective run; exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

def ListsDecided (a : Settled o) : Prop :=
  ∀ (i : graph.Instance) x l, a.f.summaries.val[i.val]? = some x →
    a.u.levels.val[i.val]? = some l → l.fixed_list = true → x.undecided.val = []

private theorem check (ok : Ready q.toSettled s) (clean : q.a.failure = none)
    (answers : Answers q.toSettled) (fixed : ListsDecided q.toSettled)
    (run : State.step s q.z q.u q.f q.overlay (.Check id) d = .ok (u,v)) :
    Ready q.toSettled u ∧ Same d v := by
  rw [State.step] at run
  obtain ⟨beforeReport,before_,run⟩ := returned run
  obtain ⟨_,get,run⟩ := returned run
  obtain ⟨_,isEmpty,run⟩ := returned run
  obtain ⟨afterReport,cycle,run⟩ := returned run
  have one := targets_same (a := q.toSettled) before_
  have sameCycle : beforeReport = afterReport := by
    split at cycle
    · exact Result.ok_injective cycle
    rename_i nonempty
    obtain ⟨_,level,cycle⟩ := returned cycle
    split at cycle
    · rename_i on
      have empty := fixed _ _ _ (read_summary.mp get) (level_at (a := q.toSettled) level) on
      simp [alloc.vec.Vec.is_empty,empty] at isEmpty
      exact (nonempty isEmpty).elim
    exact Result.ok_injective cycle
  subst afterReport
  obtain ⟨_,after_,run⟩ := returned run
  have same := one.trans (targets_same (a := q.toSettled) after_)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨t,w⟩,call,run⟩ := returned run
  have next : Ready q.toSettled t ∧ Same d w := by
    split at call
    · simp only [ok.decided,↓reduceIte] at call
      obtain ⟨⟨_,_⟩,inside,call⟩ := returned call
      obtain ⟨⟨_,_⟩,inside,endAt⟩ := returned inside
      cases Result.ok_injective endAt
      cases Result.ok_injective call
      exact ⟨⟨ok.held,rfl⟩,same.trans (closed_same clean answers inside)⟩
    cases Result.ok_injective call
    exact ⟨ok,same⟩
  obtain ⟨_,yes,run⟩ := returned run
  obtain ⟨_,no,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨enter (written (written next.1 yes) no) decl,next.2⟩

private theorem entering {site}
    (ok : Ready q.toSettled s)
    (run : State.step s q.z q.u q.f q.overlay (.Enter site) d = .ok (u,v)) :
    Ready q.toSettled u ∧ Same d v := by
  rw [State.step] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact ⟨ok,.refl _⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact ⟨ok,.refl _⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  swap
  · cases Result.ok_injective run; exact ⟨ok,.refl _⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  swap
  · cases Result.ok_injective run; exact ⟨⟨ok.held,ok.decided⟩,.refl _⟩
  obtain ⟨_,notice,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,arrive,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨enter ?_ arrive,note notice⟩
  refine ⟨ok.held.push ?_ push,ok.decided⟩
  exact True.intro

theorem step {job} (ok : Ready q.toSettled s) (clean : q.a.failure = none)
    (answers : Answers q.toSettled) (fixed : ListsDecided q.toSettled)
    (old : o.l.program.rows.val <+: q.z.rows.val)
    (allow : Allows q.toSettled job)
    (run : State.step s q.z q.u q.f q.overlay job d = .ok (u,v)) :
    Ready q.toSettled u ∧ Same d v := by
  cases job with
  | Enter => exact entering ok run
  | Check => exact check ok clean answers fixed run
  | Visit =>
    rw [State.step] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · refine visit ?_ allow clean answers run
      exact ⟨ok.held,ok.decided⟩
    cases Result.ok_injective run; exact ⟨⟨ok.held,ok.decided⟩,.refl _⟩
  | MemberGrace => exact False.elim allow
  | Children n i =>
    obtain ⟨_,_,_,get,form,hit⟩ := allow
    simp only [State.step,expr (before (nodes q) get),bind_ok,form,walk.child,walk.unary] at run
    split at run
    · simp only [bind_ok] at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨_,second,run⟩ := returned run
      cases Result.ok_injective run
      refine ⟨⟨(ok.held.push ?_ first).push ?_ second,ok.decided⟩,.refl _⟩
      · exact ⟨_,_,_,get,form,hit⟩
      exact hit
    simp only [bind_ok] at run
    cases Result.ok_injective run; exact ⟨ok,.refl _⟩
  | Arguments r i =>
    obtain ⟨_,⟨xs,get,rfl⟩,all⟩ := allow
    simp only [State.step,graph.Graph.bundle_items,fetch,deref_val,before old get,bind_ok] at run
    cases at_ : xs.val[i.val]? with
    | none =>
      rw [at_] at run
      cases Result.ok_injective run; exact ⟨ok,.refl _⟩
    | some j =>
      rw [at_] at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨_,second,run⟩ := returned run
      cases Result.ok_injective run
      refine ⟨⟨(ok.held.push ?_ first).push ?_ second,ok.decided⟩,.refl _⟩
      · exact ⟨_,⟨xs,get,rfl⟩,all⟩
      exact all _ (List.mem_of_getElem? at_)

end RustM4.Sheet.SourceSheetMoves.Audit
