import Proofs.M4.SourceJoinComparison
import Proofs.M4.SourceJoinReads
import Proofs.Write

/-! Conditional progress through a copy check. The scan after clearing
the selected flag reads every retained handle, including the target
expression needed to put an alias conflict at its own site. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def shown (g : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) : graph.Graph :=
  {g with bodies := RustM3.write g.bodies i {a with pending := false}}

def PendingCopy (ready : graph.Graph) (xs : List graph.Instance)
    (g : graph.Graph) (start : admission.declarations.Tracker) (i : graph.Instance) :=
  ∀ a, g.bodies.val[i.val]? = some a → a.pending = true →
    ∃ order, admission.order.declarations (shown g i a) (.Body i) = .ok order ∧
      JoinedOrder ready (shown g i a) xs order start

variable {ready g : graph.Graph} {xs : List graph.Instance}
  {joined : scope.Index Unit} {start : admission.declarations.Tracker}
  {i : graph.Instance}

theorem checked_copy (found : Surviving ready xs joined)
    (valid : PendingCopy ready xs g start i) (site : Option graph.Site) :
    ∃ out, admission.joining.check_copy g start joined i site = .ok out := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice graph.Algorithm)
      g.bodies.slice i = .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) :=
    RustM3.update _ _
  simp only [admission.joining.check_copy,alloc.vec.Vec.deref_mut,lift,bind_ok,
    uncurry_apply_pair,get]
  cases hit : g.bodies.val[i.val]? with
  | none => exact ⟨_,rfl⟩
  | some a =>
    cases flag : a.pending with
    | false => simp [flag]
    | true =>
      obtain ⟨order,pass,proof⟩ := valid a hit flag
      have reads := source_join_reads pass
      obtain ⟨ys,answer,out,keep,_,compare,member⟩ := compare_kept found
        (fun j seen => by obtain ⟨b,read,_⟩ := reads j seen; exact ⟨b,read⟩) proof
      unfold shown at pass keep compare
      unfold empty_access at compare
      unfold RustM3.write at pass keep compare
      simp only [flag,↓reduceIte,pass,bind_ok,core.slice.Slice.iter,keep,
        compare,uncurry_apply_pair]
      cases answer with
      | none => exact ⟨_,rfl⟩
      | some c =>
        obtain ⟨rank,test,_⟩ := Admit.ranked c.field
        obtain ⟨b,body,target⟩ := reads _ (member c rfl)
        simp only [test,bind_ok]
        split
        · have atBody := (Admit.body_iff (shown g i a) _ _).mpr body
          unfold shown RustM3.write at atBody
          rw [atBody,bind_ok]
          cases kind : b.kind <;> try exact ⟨_,rfl⟩
          obtain ⟨e,expr⟩ := target _ _ _ kind
          have atExpr := (Admit.expr_iff (shown g i a) _ _).mpr expr
          unfold shown RustM3.write at atExpr
          simp only [atExpr,bind_ok]
          exact ⟨_,rfl⟩
        exact ⟨_,rfl⟩

end RustM4.Clauses
