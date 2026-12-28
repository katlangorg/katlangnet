import Proofs.M4.HostExample

/-! A list with two positions naming the same literal pays for the
second lookup but does not expand the literal's children a second time.
The concrete debit order distinguishes work and storage failures even
when both limits are insufficient. -/

namespace RustM4.Host.Example

open Aeneas.Std katlang_kernel HostRules Structural ParentGraph
open scoped Classical

private abbrev top : Part := .Expr 1#usize
private abbrev bundle : Part := .Rows 1#usize true
private abbrev item : Part := .Expr 0#usize

def bill := [false,false,false,false,true,false,false,false,false,false,false]

private theorem repeated {d : Network} (first : d.children top = [bare bundle])
    (pairAt : d.children bundle = [rowEdge 0#usize,rowEdge 0#usize])
    (leaf : d.children item = []) (q : Part) : Multiple d top q ↔ q = item := by
  have a : destinations d top = [bundle] := by simp [destinations,first,bare]
  have b : destinations d bundle = [item,item] := by simp [destinations,pairAt,rowEdge,bare,item]
  have c : destinations d item = [] := by simp [destinations,leaf]
  have walk : Tour d [] [top] [top,bundle,item] := by
    refine .enter (by simp) ?_
    rw [a]
    refine .enter (by simp [bundle,top]) ?_
    rw [b]
    refine .enter (by simp [item,bundle,top]) ?_
    rw [c]
    exact .skip (by simp) .halt
  have same : Multiple d top q ↔
      2 ≤ [top,bundle,item,item].countP (fun p => decide (p = q)) := by
    constructor
    · rintro ⟨ps,go,number⟩
      rw [go.unique walk] at number
      simpa [a,b,c] using number
    intro number
    exact ⟨_,walk,by simpa [a,b,c] using number⟩
  rw [same]
  by_cases x : q = item
  · subst q
    simp [item,bundle,top]
  by_cases y : q = top
  · subst q
    simp [item,bundle,top]
  by_cases z : q = bundle
  · subst q
    simp [item,bundle,top]
  simp [Ne.symm x,Ne.symm y,Ne.symm z,x]

theorem Holds.trace {g : graph.Graph} {x : graph.Number} {d : Network}
    (h : Holds g x) (table : Admit.Walk.Table g d) (here : top ∈ d.nodes) :
    Charges d top [] [.enter top] bill := by
  have first := (h.kids (table.read _ here)).1 rfl
  have there : bundle ∈ d.nodes := table.closed _ here (bare bundle) (by simp [first])
  have pairAt := (h.kids (table.read _ there)).2.1 rfl
  have last : item ∈ d.nodes := table.closed _ there (rowEdge 0#usize) (by simp [pairAt])
  have leaf := (h.kids (table.read _ last)).2.2 rfl
  have dup := repeated first pairAt leaf
  refine .visit trivial (by simp) (by simp [dup,item,top]) ?_
  refine .next (k := 1#usize) (e := bare bundle) trivial (by rw [first]; rfl) (by simp) ?_
  refine .visit trivial (by simp [bare,bundle,top]) (by simp [bare,dup,bundle,item]) ?_
  refine .next (k := 1#usize) (e := rowEdge 0#usize) trivial ?_ (by simp) ?_
  · change (d.children bundle)[0]? = _
    rw [pairAt]
    rfl
  refine .visit trivial (by simp [top,bundle,bare,rowEdge]) (by simp [dup,bare,rowEdge,item]) ?_
  refine .close ?_ ?_
  · change (d.children item)[0]? = none
    rw [leaf]
    rfl
  refine .next (k := 2#usize) (e := rowEdge 0#usize) trivial ?_ (by simp) ?_
  · change (d.children bundle)[1]? = _
    rw [pairAt]
    rfl
  refine .reuse trivial (by simp) ((dup item).mpr rfl) (.close ?_ (.close ?_ .endAt))
  · change (d.children bundle)[2]? = none
    rw [pairAt]
    rfl
  rw [first]
  rfl

theorem payment_order (w u : Usize) :
    debit w u 7 3 bill = .Limit (.Work w) ∧
    debit w u 4 2 bill = .Limit (.Work w) ∧
    debit w u 5 2 bill = .Limit (.Storage u) ∧
    debit w u 8 3 bill = .Limit (.Work w) ∧
    debit w u 11 3 bill = .Admitted ∧
    debit w u 11 6 bill = .Admitted := by
  simp [debit,bill]

theorem shared_bill :
    ∃ (s : host.Submission) (g : graph.Graph) (a : alloc.vec.Vec host.Access)
      (d : Network), Built s [] ∧
      host.submit s (.Expression 1#usize) = .ok ⟨g,a,.Expression 1#usize,.Admitted⟩ ∧
      Admit.Walk.Table g d ∧ top ∈ d.nodes ∧ Charges d top [] [.enter top] bill ∧
      ∃ (order : admission.order.Order) (m : Meter),
        admission.order.declarations g top = .ok order ∧ InitialMeter g m ∧
        admission.validation.check g order top = .ok (forecast m bill) ∧
        forecast m bill = .Admitted := by
  obtain ⟨s,g,a,_,built,_,_,short,_,_,run,_,⟨_,h⟩,d,_,_,table,here,_⟩ := shared
  have trace := h.trace table here
  obtain ⟨order,declared,_,survey⟩ := Admit.Walk.survey table here
  obtain ⟨m,init,check⟩ := plain_charges table here survey (.no_bodies h.bodies trivial)
  exact ⟨s,g,a,d,built,run,table,here,trace,order,m,declared,init,check bill trace,
    short.fits table here init trace⟩

end RustM4.Host.Example
