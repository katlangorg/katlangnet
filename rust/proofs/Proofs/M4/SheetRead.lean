import Proofs.M4.SheetSupply

/-! Reconstruction in the forward direction. Each declared head and
argument list comes from the same graph as the selected member. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {a : Analysis} {m : graph.Member} {t : Text} {id : graph.Instance}
  {root : graph.Algorithm} {row : graph.Node}

set_option maxHeartbeats 3200000 in
theorem Application.read {w} (aligned : Ownership.Aligned a.scopes.captures)
    (h : Application t g a m row w) :
    projection.application a m row w = .ok (.Ok (.Application w)) := by
  obtain ⟨p,proc,params,item,call,callee,args,nodes,decl,owner,⟨nameSite,site,unit,span⟩,_,
    marker,written,pending,block,props,⟨xs,opens,empty⟩,noModule,head,binders,single,body,
    atRow,⟨loc,whereAt,top,extent⟩,term,target,values,slots⟩ := h
  have openRead : graph.Graph.bundle_items a.program proc.opens = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,opens]
  have parametersAt := parameters owner head binders
  have argsAt := supply aligned values slots
  simp [projection.application,(Admit.property_iff ..).mpr decl,Transport.body owner,
    site,Here.same unit span,written,pending,block,props,openRead,empty,
    alloc.vec.Vec.is_empty,alloc.vec.Vec.length,core.slice.Slice.is_empty,Slice.length,
    marker,noModule,core.option.Option.is_some,single.only,Spread.expression atRow,term,
    whereAt,Here.same top extent,target.member,parametersAt,body.project aligned,argsAt,
    span,extent]

set_option maxHeartbeats 1500000 in
theorem published {ps w} (aligned : Ownership.Aligned a.scopes.captures)
    (stored : a.program.bodies.val[id.val]? = some root)
    (done : root.pending = false) (opens : Bundle a.program root.opens [])
    (head : a.program.patterns.val[root.parameters.val]? = some ps) (nil : ps.val = [])
    (one : Bundle a.program root.output [row]) (h : Content t g a root row w) :
    projection.published a id w = .ok (.Ok w) := by
  obtain ⟨xs,get,empty⟩ := opens
  have read : graph.Graph.bundle_items a.program root.opens = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,get]
  have params : graph.Graph.items a.program root.parameters = .ok (alloc.vec.Vec.deref ps) := by
    simp [graph.Graph.items,fetch,head]
  cases w with
  | Literal v =>
    obtain ⟨props,_,node,atom⟩ := h
    simp [projection.published,Transport.body stored,done,read,empty,params,nil,one.only,
      core.slice.Slice.is_empty,Slice.length,props,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,
      Spread.expression node,atom.project]
  | Application w =>
    obtain ⟨m,props,app⟩ := h
    simp [projection.published,Transport.body stored,done,read,empty,params,nil,one.only,
      core.slice.Slice.is_empty,Slice.length,props,fetch,eqval,app.read aligned]

end RustM4.Sheet
