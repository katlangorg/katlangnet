import Proofs.M4.ProjectionLoop
import Proofs.M4.ProjectionStorage

/-! The parameter pass reads the submitted owner's exact signature.
Names, source units and modes are all checked. Wrong lengths and
invalid patterns are ordinary refusals. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

theorem compare_site (site : Option graph.Site) (span : source.Span) :
    ∃ b, projection.same site span = .ok b := by
  cases site with
  | none => exact ⟨false,rfl⟩
  | some s =>
    simp only [projection.same,graph.Site.in_document,bind_ok]
    split
    · split <;> exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩

theorem constant (t : graph.Term) (lit : syntax.Literal) :
    ∃ r, projection.constant t lit = .ok r := by
  rw [projection.constant.eq_def]
  cases t with
  | Boolean b => cases lit with
    | Boolean c => cases b <;> cases c <;> exact ⟨_,rfl⟩
    | Empty => exact ⟨_,rfl⟩
  | Empty => cases lit <;> exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem parameter (p : graph.Pattern) (y : syntax.Parameter) :
    ∃ r, projection.parameter p y = .ok r := by
  rw [projection.parameter]
  cases p.kind with
  | Bind b =>
    cases p.written with
    | none => exact ⟨_,rfl⟩
    | some s =>
      obtain ⟨ok,same⟩ := compare_site (some s) y.name
      simp only [same,bind_ok]
      cases b.mode <;> cases ok <;> cases y.collecting <;> exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem parameters {g : graph.Graph} {id : graph.Instance}
    (table : Stored g) (atId : id.val < g.bodies.val.length) (w : Slice syntax.Parameter) :
    ∃ result, projection.parameters g id w = .ok result := by
  obtain ⟨b,read,valid,_⟩ := body table atId
  obtain ⟨actual,items⟩ := patterns valid.2.2.1
  simp only [projection.parameters,read,items,bne_iff_ne,ne_eq,eqval,Slice.len_val,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  split
  · exact ⟨_,rfl⟩
  next size =>
    suffices ∃ v, projection.parameters_loop ⟨⟨actual,0⟩,0#usize⟩ w
        (alloc.vec.Vec.new _) none = .ok v by
      obtain ⟨⟨v,f⟩,call⟩ := this
      rw [call,bind_ok,uncurry_apply_pair]
      cases f <;> exact ⟨_,rfl⟩
    refine combined w projection.parameter (fun i a f => projection.parameters_loop i w a f)
      ?_ ?_ ?_ (i := ⟨⟨actual,0⟩,0#usize⟩) (rest_start _) (by simpa using size)
      (fun p _ => parameter p) _ _ (by simp)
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

end RustM4.DeliveryProof
