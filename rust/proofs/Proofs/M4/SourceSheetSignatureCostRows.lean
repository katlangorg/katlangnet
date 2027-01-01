import Proofs.M4.SourceSheetSignatureCostDetect
import Proofs.M4.SourceSheetExposureShape

/-! The rows actually passed to role assignment. The body read is a
parameter by the settled projection, including the coincident spelling
cases. No claim about the spelling of an arbitrary call is needed. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open SourceSheetAnswers
open SourceSheetExposure (bundle)

variable {o : Opening} {a : Settled o} {g : graph.Graph} {n : graph.Node}
  {m : overlay.Map} {P : graph.Node → Prop}

private theorem atom {x v} (get : g.nodes.val[n.val]? = some x) (form : Atom x.term v)
    (r : signature.Role) : Term g n r := by
  generalize eq : x.term = t at form
  cases form with
  | empty => exact .empty ((Admit.expr_iff ..).mpr get) eq
  | boolean => exact .bool ((Admit.expr_iff ..).mpr get) eq

private theorem callee {k} (read : Reads g n k) : Term g n .Callable := by
  obtain ⟨_,hit,form⟩ := read
  exact .read ((Admit.expr_iff ..).mpr hit) form

private theorem argument {k w} (inner : Inner g k n w) (r : signature.Role) : Term g n r := by
  cases inner with
  | constant read v => exact atom read v r
  | nested read form _ f args =>
    obtain ⟨_,get,nil⟩ := bundle args
    exact .call ((Admit.expr_iff ..).mpr read) form (callee f) get (by simp [nil])

private theorem root (o : Opening) (r : signature.Role) : Term o.l.program o.row r := by
  have shape := scene o
  generalize o.c = c, o.p.worksheet = w at shape
  cases shape with
  | literal _ _ read v => exact atom read v r
  | call _ _ cl =>
    obtain ⟨⟨_,read,form,_⟩,f,args,each⟩ := cl.call
    obtain ⟨_,get,slots⟩ := bundle args
    refine .call ((Admit.expr_iff ..).mpr read) form (callee f) get ?_
    intro i hit role
    rw [slots] at hit
    obtain ⟨_,_,slot⟩ := partner each.flip i hit
    cases slot with
    | plain t => exact argument t role
    | spread read form t =>
      exact .spread ((Admit.expr_iff ..).mpr read) form (argument t _)

private def ReadyRow (a : Settled o) (P : graph.Node → Prop) (n : graph.Node) :=
  (∀ r, Term o.l.program n r) ∨ (P n ∧ Formal a n)

private theorem readyRow (answers : Answers a)
    (visited : ∀ d, o.c = some d → ∀ k, Reads o.l.program d.item k → P d.item)
    {i : graph.Instance} {l : scope.Level} {row}
    (mem : i ∈ a.u.order.val) (read : scope.Scopes.level a.u i = .ok l)
    (hit : row ∈ l.written.val) : ReadyRow a P row.value := by
  obtain ⟨v,get,eq⟩ := previous a (Configured.SourceAnswering.level_iff.mp read)
  have same := congrArg scope.Level.written eq
  change v.written = l.written at same
  rw [←same] at hit
  rw [(Ownership.Settlement.tracks a.settle).order] at mem
  have at_ := List.mem_map_of_mem (f := scope.Row.value) hit
  rw [SourceSheetAnswers.rows mem get,List.mem_singleton] at at_
  rw [at_]
  split
  · exact .inl (root o)
  cases h : o.c with
  | none => exact .inl (root o)
  | some d =>
    obtain ⟨app,cl⟩ := clause h
    change ReadyRow a P d.item
    have item := cl.item
    generalize app.body = w at item
    cases item with
    | constant read v => exact .inl (atom read v)
    | @read x k _ _ _ _ read term _ _ member kind key =>
      have here : Reads o.l.program d.item k := ⟨x,read,term⟩
      obtain ⟨_,_,_,_,entry⟩ := a.binding h member kind
      rw [key] at entry
      exact .inr ⟨visited d h k here,k,_,here,answers.formal d h k here ⟨_,entry⟩⟩

theorem rows (prior : Copies a P m g) (answers : Answers a)
    (visited : ∀ d, o.c = some d → ∀ k, Reads o.l.program d.item k → P d.item) :
    Rows g a.u m := by
  intro i mem l read row hit p at_ r
  have ok := readyRow answers visited mem read hit
  have node : ∃ x, o.l.program.nodes.val[row.value.val]? = some x := by
    rcases ok with t|⟨_,_,_,⟨x,get,_⟩,_⟩
    · exact (t r).existsAt
    exact ⟨x,get⟩
  obtain ⟨x,get⟩ := node
  obtain ⟨q,seen,same,keep,done⟩ := prior.place row.value x get
  simp [overlay.Map.at,fetch,seen] at at_
  subst p
  rw [same]
  rcases ok with t|⟨there,param⟩
  · exact keep r (t r)
  exact done there param r

end RustM4.Sheet.SourceSheetSignatureCost
