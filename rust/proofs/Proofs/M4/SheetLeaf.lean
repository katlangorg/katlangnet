import Relations.M4.Worksheet
import Proofs.M4.CallSite
import Proofs.M4.Captured
import Proofs.M4.Transport

/-! Read back the leaves of a worksheet from the graph. The lookup
obligation on a captured name is membership in the scope table. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {a : Analysis} {m : graph.Member} {i n : graph.Node} {t : Text}

theorem Here.same {site : graph.Site} {s : source.Span} (unit : site.unit = 0#usize)
    (span : site.span = s) : projection.same (some site) s = .ok true := by
  simp [projection.same,graph.Site.in_document,unit,span]

theorem Atom.project {x v} (h : Atom x v) : projection.constant x v = .ok (.Ok v) := by
  cases h with
  | empty => rfl
  | boolean b => cases b <;> rfl

theorem Bundle.only {g k v} (h : Bundle g k [v]) : graph.Graph.only g k = .ok (some v) := by
  obtain ⟨_,read,single⟩ := h
  exact Transport.only_some read single

theorem Origin.read {r} (h : Origin a n i r) :
    overlay.Map.source a.map n = .ok (some i) ∧
    ∃ ref, «structure».Facts.reference a.facts i = .ok ref ∧ ref.resolution = r := by
  obtain ⟨p,ref,get,origin,read,eq⟩ := h
  exact ⟨by rw [Spread.source get];simp [Spread.written,origin],
    ref,by simp [«structure».Facts.reference,fetch,read],eq⟩

theorem Target.member (h : Target a m n) : projection.member a n m = .ok true := by
  obtain ⟨p,x,_,decl,node,term,atN⟩ := h
  obtain ⟨place,ref,get,selection⟩ := atN.read
  simp [projection.member,Spread.expression node,term,place,get,selection,
    (Admit.property_iff ..).mpr decl]

theorem Binder.parameter {g p w} (h : Binder t g p w) :
    projection.parameter p w = .ok (.Ok w) := by
  obtain ⟨b,kind,⟨site,written,unit,span⟩,_,mode⟩ := h
  rcases w with ⟨s,c⟩
  cases c <;> simp [projection.parameter,kind,written,mode,Here.same unit span,span]

theorem Use.completed {wordId s} (aligned : Ownership.Aligned a.scopes.captures)
    (h : Use t g a m n wordId s) :
    ∃ p i ref x b, graph.Graph.property a.program m = .ok p ∧
      overlay.Map.source a.map n = .ok (some i) ∧
      «structure».Facts.reference a.facts i = .ok ref ∧ ref.resolution = .Parameter p.body ∧
      graph.Graph.expr a.program i = .ok x ∧ x.term = .Read wordId ∧
      scope.Scopes.completed a.scopes a.program p.body wordId = .ok (some b) := by
  obtain ⟨p,proc,i,x,l,b,decl,read,origin,node,term,_,level,entry⟩ := h
  obtain ⟨source,ref,get,eq⟩ := origin.read
  obtain ⟨o,index,found⟩ := Ownership.indexed aligned (Access.binderHead l proc) wordId
  rw [(found b).mpr entry] at index
  exact ⟨p,i,ref,x,b,(Admit.property_iff ..).mpr decl,source,get,eq,Spread.expression node,
    term,Access.head_read level read index⟩

set_option maxHeartbeats 1500000 in
theorem Expr.project {role w} (aligned : Ownership.Aligned a.scopes.captures)
    (h : Expr t g a m role n w) : projection.expression a m n w role = .ok (.Ok w) := by
  rcases w with ⟨term,s⟩
  obtain ⟨x,node,⟨site,extent,unit,span⟩,leaf⟩ := h
  change Leaf t g a m n role x.term term at leaf
  have same := Here.same unit span
  change site.span = s at span
  change projection.same (some site) s = .ok true at same
  generalize eq : x.term = form at leaf
  cases leaf with
  | constant literal =>
    simp [projection.expression,Spread.expression node,extent,same,span,eq,literal.project]
  | read use =>
    obtain ⟨_,_,_,_,_,decl,src,get,res,orig,word,hit⟩ := use.completed aligned
    simp [projection.expression,Spread.expression node,extent,same,span,eq,decl,src,get,res,
      orig,word,hit,core.option.Option.is_none]
  | nested target bundle =>
    obtain ⟨_,args,empty⟩ := bundle
    simp [projection.expression,Spread.expression node,extent,same,span,eq,target.member,
      graph.Graph.bundle_items,fetch,args,core.slice.Slice.is_empty,Slice.length,empty]

end RustM4.Sheet
