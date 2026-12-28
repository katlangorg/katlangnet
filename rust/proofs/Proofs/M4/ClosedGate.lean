import Proofs.M4.Table
import Proofs.M4.Cardinality

namespace RustM4.Rounds.Law

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

def closed : signature.Answer :=
  ⟨0#usize,0#usize,none,false,false⟩

abbrev blank : Facts := ⟨fun _ => closedFact⟩

abbrev gate (p : Law) := gateState p.system p.opened p.members p.lower

theorem initial {g : graph.Graph} {xs : alloc.vec.Vec graph.Pattern} (zero : g.patterns.val[0]? = some xs)
    (empty : xs.val = []) : signature.shapes.answer g 0#usize = .ok closed := by
  have shape := Cardinality.requires g 0#usize xs zero
  rw [empty,Cardinality.empty] at shape
  simp [signature.shapes.answer,shape,closed]

variable {p : Law} {a : State} {r : Reading}

structure Start (p : Law) (a : State) (r : Reading) : Prop where
  clean : a.bill.failure = none
  readable : valid r p.ks
  zero : ∃ xs, a.graph.patterns.val[0]? = some xs ∧ xs.val = []
  meaning : p.decode a.graph closed = some closedFact
  invariant : ∀ t, Updates r t p.ks (List.replicate p.ks.length (some closed)) → p.domain a t

theorem beginAt (law : p.Good) (start : p.Start a r) :
    signature.shapes.answer a.graph 0#usize = .ok closed ∧
    ∃ t, signature.rounds.Reading.reset r p.context.members (some closed) = .ok t ∧
      p.Current a t blank := by
  obtain ⟨xs,zero,empty⟩ := start.zero
  obtain ⟨t,run,updates⟩ := reset (keys := p.context.members) start.readable law.unique (some closed)
  refine ⟨initial zero empty,t,run,start.invariant t updates,?_,start.clean,?_⟩
  · intro k h
    rw [updates.size]
    exact start.readable k h
  change Matches p.decode a.graph p.context.members.val
    (p.context.members.val.map (cell t)) blank
  rw [updates.written]
  intro j k atJ
  have index := (List.getElem?_eq_some_iff.mp atJ).choose
  exact ⟨closed,by simp [index],start.meaning,rfl⟩

abbrev component (p : Law) (a : State) (r : Reading) (recursive : Bool) :=
  signature.rounds.Reading.component r a.graph p.context.env p.context.equations
    p.context.members recursive a.bill

def afterGate (p : Law) (a : State) (r : Reading) : Result (Reading × graph.Graph × budget.Meter) :=
  if gateLifts p.system p.opened p.members p.lower then
    signature.rounds.Reading.settle r a.graph p.context.env p.context.equations p.context.members a.bill
  else .ok (r,a.graph,a.bill)

theorem enter (law : p.Good) (start : p.Start a r) {recursive}
    (edges : Internal p.system p.opened p.members recursive) :
    (∃ (b : State) (u : Reading), p.Current b u p.gate ∧ Progress a.bill b.bill ∧
      p.component a r recursive = p.afterGate b u) ∨
    (∃ (b : State) (u : Reading),
      p.component a r recursive = .ok (u,b.graph,b.bill) ∧ b.bill.failure ≠ none) := by
  obtain ⟨shape,t,reset,current⟩ := beginAt law start
  have ready := linked law
  rw [component,signature.rounds.Reading.component,shape,bind_ok,reset,bind_ok]
  rcases ready.one a t blank current with available | stops
  · obtain ⟨single⟩ := available
    obtain ⟨z,run,values,len⟩ := batch single.evaluate
    obtain ⟨_,_,u,install,active,_⟩ := single.apply z values
    have ok : p.Current single.finish u p.gate := active
    have read := lifts (keys := p.context.members) ok.validKeys
    have check := gate_test (keys := p.context.members) rfl edges (derived ok.cells)
    refine .inl ⟨single.finish,u,ok,progress single.evaluate law.nonempty,?_⟩
    unfold round at run
    rw [run,bind_ok,afterGate,←check]
    cases recursive <;> simp [len,install,read]
  obtain ⟨b,u,broken,failed,clear⟩ := stops
  have run := stopped broken
  unfold round at run
  have nonempty : p.context.members.val ≠ [] := law.nonempty
  exact .inr ⟨b,u,by simp [run,nonempty,clear],failed⟩

end RustM4.Rounds.Law
