import Proofs.M4.AssignedConflict
import Proofs.M4.RepeatedName

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part} {root : Part} {order : admission.order.Order}
  {i : graph.Instance} {a : graph.Algorithm} {tag : Usize}

theorem conflictNext {os seen : List Occurrence} {c : admission.Conflict}
    (mem : c ∈ differences seen os) : ∃ o ∈ os, o.id = c.next := by
  induction os generalizing seen with
  | nil => cases mem
  | cons b os ih =>
    rw [differences] at mem
    rcases List.mem_append.mp mem with now|later
    · have h : compareWith seen b = some c := by simpa using now
      unfold compareWith at h
      cases one : reference seen b.identity with
      | none => simp [one] at h
      | some a =>
        cases two : difference a b with
        | none => simp [one,two] at h
        | some k =>
          have eq : admission.Conflict.mk a.id b.id k = c := by simpa [one,two] using h
          exact ⟨b,by simp,by rw [←eq]⟩
    obtain ⟨o,ho,next⟩ := ih later
    exact ⟨o,List.mem_cons_of_mem _ ho,next⟩

theorem writtenAddress {ts : List Step} {os : List Occurrence} {o : Occurrence}
    (items : List.Forall₂ (Item g l) ts os) (mem : o ∈ os) :
    ∃ k, (o.id,k) ∈ ts := by
  induction items with
  | nil => cases mem
  | @cons t y rest _ item _ ih =>
    rcases List.mem_cons.mp mem with eq|other
    · obtain ⟨b,_,_,value⟩ := item
      exact ⟨t.2,by simp [eq,value]⟩
    obtain ⟨k,used⟩ := ih other
    exact ⟨k,List.mem_cons_of_mem _ used⟩

theorem blameAddress {c : admission.Conflict} (table : Table g d) (here : root ∈ d.nodes)
    (choice : FirstConflict g acc d root (some c)) :
    preflight.Part.Body c.next ∈ d.nodes ∧ ∃ b, g.bodies.val[c.next.val]? = some b := by
  obtain ⟨ys,os,tour,⟨l,_,list⟩,eq⟩ := choice
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some eq.symm
  obtain ⟨o,mem,addr⟩ := conflictNext (List.mem_of_find?_eq_some hit)
  obtain ⟨k,used⟩ := writtenAddress list mem
  obtain ⟨p,hp,get⟩ := List.mem_filterMap.mp used
  obtain ⟨rfl,b,read,_⟩ := writtenBody get
  rw [←addr]
  exact ⟨reachableNodes table here tour hp,b,read⟩

end RustM4.Written.Keys
