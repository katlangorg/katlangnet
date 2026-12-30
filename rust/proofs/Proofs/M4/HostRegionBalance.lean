import Proofs.M4.HostRegionCost

/-! The two sums in the graph bound account separately for the region
pass and the remaining work of the validation stack. Split the bound
at the actual clock handed to that stack, keeping the very same cover. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Regions (Store Width scanWork scanStorage)

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}
    {clock m : Meter} {r : Store}

def stackWork (g : graph.Graph) (d : Network) (n height steps : Nat)
    (keys : List ContextKey) (places : List Place) : Nat :=
  2 + n * height + (keys.map (visitWork g d n height)).sum +
    (places.length + 1) * (1 + steps + height)

def stackStorage (g : graph.Graph) (steps : Nat) (keys : List ContextKey) (places : List Place) : Nat :=
  (keys.map (visitStorage g)).sum + ((places.length + 1) * (6 + 3 * (steps + 1)) : Nat)

structure Left (g : graph.Graph) (root : Part) (s : admission.order.Order) (r : Store)
    (m : Meter) (d : Network) (keep : graph.Instance → Bool) (names : List graph.Name)
    (keys : List ContextKey) (places : List Place) (height steps : Nat) : Prop where
  table : Table g d
  here : root ∈ d.nodes
  sequence : Admit.Walk.Sequence g d root s
  survey : Surveyed g d root s
  covers : Covers g d root keep names keys places height steps
  width : Width r names.length
  room : Room m (stackWork g d names.length height steps keys places) (stackStorage g steps keys places)

theorem remaining (fits : FitsContexts g root) (order : admission.order.declarations g root = .ok s)
    (initial : InitialMeter g clock)
    (pass : admission.regions.Regions.new g s clock = .ok (r,m)) :
    ∃ d keep names keys places height steps, Left g root s r m d keep names keys places height steps := by
  obtain ⟨size,edge,d,xs,keep,names,keys,places,h,k,table,here,tour,covers,time,space⟩ := fits
  obtain ⟨_,run,seq,sv⟩ := Admit.Walk.survey table here
  cases Result.ok_injective (order.symm.trans run)
  obtain ⟨bill,width⟩ := Regions.tour_cost table here sv seq tour (names := names) covers.heads pass
  refine ⟨d,keep,names,keys,places,h,k,table,here,seq,sv,covers,width,bill _ _ ?_⟩
  refine ⟨?_,initial.scope,?_,?_⟩
  · rw [initial.source,ite_eq_right (by omega)]
  · rw [initial.empty.1,initial.work]
    simpa only [scanWork,stackWork,Nat.zero_add,Nat.add_assoc] using time
  rw [initial.empty.2,initial.storage]
  simpa only [scanStorage,stackStorage,Nat.zero_add,Nat.add_assoc] using space

end RustM4.HostRules.Allowance
