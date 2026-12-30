import Proofs.M4.ImportLimit
import Proofs.M4.FlagWrites
import Proofs.M4.Request

/-! A discovered clause consumes at most one waiting slot. A second
directive can be in an already flagged clause. Its fixed diagnostic
is still produced by the spelling pass. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l k : Loader} {g h : graph.Graph} {x : modules.discover.Load}
  {b : modules.discover.Waiting} {c : Context}

theorem postpone (valid : b.body.val < g.bodies.val.length)
    (room : l.state.deferred.val.length < Usize.max) (x : modules.discover.Load) (c : Context) :
    ∃ k h, Loader.defer l g b x c = .ok (k,h) ∧
      k.state.deferred.val.length ≤ l.state.deferred.val.length + 1 := by
  have found := List.getElem?_eq_getElem valid
  have body := (Admit.body_iff g b.body _).mpr found
  rw [Loader.defer,body,bind_ok]
  split
  · exact ⟨_,_,rfl,Nat.le_succ _⟩
  rw [Lowering.edit found,bind_ok,uncurry_apply_pair]
  let pending : WaitingBody :=
    ⟨b.body,x.node,c.owner,c.depth,c.base,b.level,none⟩
  obtain ⟨v,push,eq⟩ := RustM2.push l.state.deferred pending room
  unfold pending at push
  rw [push,bind_ok]
  exact ⟨_,_,rfl,by simp [eq]⟩

theorem delayed_visit (branch : x.branch = some b)
    (delay : Loader.defer l g b x c = .ok (k,h)) (inputs : modules.source.Inputs)
    (n : reports.Reports) :
    ∃ out, Loader.visit l g n inputs c x = .ok (k,h,out) := by
  let site := Loading.origin k c {x with branch := some b}
  have diagnostic (issue : modules.source.Issue) :
      ∃ out, reports.Reports.error n .Loading site (.Loading issue) = .ok out :=
    Configured.report _ _ _ _ _
  obtain ⟨_,runtime⟩ := diagnostic .Runtime
  obtain ⟨_,arity⟩ := diagnostic .Arity
  obtain ⟨_,literal⟩ := diagnostic .NonLiteral
  simp only [site,Loading.origin] at runtime arity literal
  cases form : x.form <;>
    simp only [Loader.visit,Loader.spelling,branch,delay,bind_ok,uncurry_apply_pair,form,
      core.option.Option.is_some,core.option.Option.is_none,Loading.placed,Loading.origin,
      runtime,arity,literal,Option.isNone,Option.isSome,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨_,rfl⟩

end RustM4.SourceImage.Imported
