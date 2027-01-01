import Proofs.M4.SourceSheetMovesIngress

/-! The handlers need only two facts about the selection besides the
schedule. The marker field on each live use is already accounted for
by the rewrite visit. No fact about the import or fault index is used. -/

namespace RustM4.Sheet.SourceSheetMoves.Emission

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Access.Root reports.formation

variable {o : Opening} {a : Settled o} {q : Edited o} {id : graph.Instance}
  {d v : reports.Reports} {g : graph.Graph} {sel : signature.Selection}
  {f : Formation} {job : completion.Event} {n : graph.Node}

structure Flags (sel : signature.Selection) : Prop where
  shape : ∀ a, some a ∈ sel.answers.val → a.violation = none
  spare : ∀ (n : graph.Node) x, sel.system.uses.val[n.val]? = some x →
    ¬Pages.Live sel n → x.spread_requires_call = true → x.marker = none

private theorem clause (run : Reports.clause d g a.u sel id = .ok v) : Same d v := by
  unfold Reports.clause at run
  obtain ⟨r,get,run⟩ := returned run
  have none_ : r = none := by
    unfold scope.deferred.Scopes.starts_region at get
    obtain ⟨_,_,get⟩ := returned get
    split at get
    · obtain ⟨_,_,get⟩ := returned get
      simp [fetch,a.order.2.1] at get
      exact get.symm
    exact (Result.ok_injective get).symm
  subst r
  cases Result.ok_injective run
  exact .refl _

private theorem shape (flags : Flags sel)
    (run : Reports.signature_shape d g sel id = .ok v) : Same d v := by
  unfold Reports.signature_shape at run
  obtain ⟨key,_,run⟩ := returned run
  cases key with
  | none => cases Result.ok_injective run; exact .refl _
  | some k =>
    obtain ⟨answer,get,run⟩ := returned run
    cases answer with
    | none => cases Result.ok_injective run; exact .refl _
    | some ans =>
      have mem : some ans ∈ sel.answers.val := by
        simp only [signature.Selection.answer,fetch,deref_val,bind_ok] at get
        cases eq : sel.answers.val[k.val]? with
        | none => simp [eq] at get
        | some a =>
          simp [eq] at get
          exact get ▸ List.mem_of_getElem? eq
      dsimp only at run
      rw [flags.shape _ mem] at run
      cases Result.ok_injective run
      exact .refl _

private theorem lifting (empty : f.changes.issues.val = [])
    (run : Reports.lifting d f n = .ok v) : Same d v := by
  unfold Reports.lifting at run
  obtain ⟨opt,_,run⟩ := returned run
  cases opt with
  | none => cases Result.ok_injective run; exact .refl _
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    simp [Reports.forwards,fetch,empty] at run
    subst v
    exact .refl _

private theorem slot (flags : Flags q.sel) (order : Pages.Schedule q.k q.u q.sel q.f)
    (choices : f.choices = q.sel) (run : Reports.slot d f n = .ok v) : Same d v := by
  unfold Reports.slot at run
  obtain ⟨x,get,run⟩ := returned run
  rw [choices] at get
  split at run
  · rename_i needs
    have off : x.marker = none := by
      by_cases live : Pages.Live q.sel n
      · obtain ⟨i,mem,here⟩ := live
        obtain ⟨_,_,_,_,_,_,all⟩ := (order.page _ mem).body
        exact ((all _ here).2.use x get).2.2.1
      exact flags.spare n x (Configured.SourceFinalPlans.usage_read get) live needs
    rw [off] at run
    cases Result.ok_injective run; exact .refl _
  cases Result.ok_injective run; exact .refl _

private theorem marked (run : Reports.marked d q.z q.sel q.u id = .ok v) : Same d v := by
  unfold Reports.marked at run
  obtain ⟨l,get,run⟩ := returned run
  cases gate : l.ingress with
  | none => rw [gate] at run; cases Result.ok_injective run; exact .refl _
  | some how =>
    rw [gate] at run
    cases how <;> try (cases Result.ok_injective run; exact .refl _)
    obtain ⟨_,read,run⟩ := returned run
    rw [marker (q := q) (Audit.level_at (a := q.toSettled) get) gate read] at run
    cases Result.ok_injective run
    exact .refl _

def pass (q : Edited o) (first : scope.Index Usize) : Formation :=
  ⟨q.z,q.sel,q.ed,first,⟨q.u,q.f,q.overlay⟩⟩

theorem handle {first} (flags : Flags q.sel) (order : Pages.Schedule q.k q.u q.sel q.f)
    (empty : q.ed.issues.val = []) (run : Formation.handle (pass q first) job d = .ok v) :
    Same d v := by
  unfold Formation.handle at run
  cases job with
  | Enter =>
    obtain ⟨_,enter,run⟩ := returned run
    exact (Audit.note enter).trans (clause (a := q.toSettled) run)
  | Visit => exact lifting (f := pass q first) empty run
  | Slot => exact slot (f := pass q first) flags order rfl run
  | Signature =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    swap
    · cases Result.ok_injective run; exact .refl _
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact .refl _
    exact shape flags run
  | Marker =>
    obtain ⟨row,_,run⟩ := returned run
    cases row with
    | none => cases Result.ok_injective run; exact .refl _
    | some _ =>
      obtain ⟨_,_,run⟩ := returned run
      split at run
      swap
      · cases Result.ok_injective run; exact .refl _
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact .refl _
      exact marked (q := q) run

end RustM4.Sheet.SourceSheetMoves.Emission
