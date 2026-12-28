import Relations.M4.Caller
import Proofs.M4.SubmissionSize
import Proofs.M4.SubmittedPatterns
import Proofs.M4.SubmittedAlgorithms
import Proofs.M4.HostWords

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM2

variable {qs : List Request} {ids : List Usize} {s : host.Submission}

private theorem first : ∃ s, host.submission = .ok s ∧ Blank s := by
  have wide := room
  obtain ⟨r,row,rowVal⟩ := RustM2.push (alloc.vec.Vec.new (Vec graph.Node))
    (alloc.vec.Vec.new graph.Node) (by simp only [new_val,List.length_nil]; omega)
  obtain ⟨p,group,groupVal⟩ := RustM2.push (alloc.vec.Vec.new (Vec graph.Pattern))
    (alloc.vec.Vec.new graph.Pattern) (by simp only [new_val,List.length_nil]; omega)
  simp only [host.submission,graph.Graph.empty,graph.Names.new,catalog.Catalog.new,bind_ok,row,group]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by simpa using rowVal,by simpa using groupVal,
    rfl,rfl,rfl,rfl,rfl⟩

theorem Calls.built (run : Calls qs ids s) : Built s (qs.filterMap parent) := by
  induction run with
  | start start => exact .start start
  | next _ call ih =>
    cases call with
    | word h => simpa [List.filterMap_cons,parent] using Built.name ih h
    | expression h => simpa [List.filterMap_cons,parent] using Built.expr ih h
    | rows h => simpa [List.filterMap_cons,parent] using Built.rows ih h
    | patterns h => simpa [List.filterMap_cons,parent] using Built.patterns ih h
    | level h => simpa [List.filterMap_cons,parent] using Built.level ih h
    | named h => simpa [List.filterMap_cons,parent] using Built.named ih h
    | builtin h => simpa [List.filterMap_cons,parent] using Built.builtin ih h
    | algorithm h => simpa [List.filterMap_cons,parent] using Built.algorithm ih h

private theorem next (run : Calls qs ids s) (record : Record qs ids s)
    (q : Request) (room : size qs + charge q ≤ Usize.max) :
    ∃ id t, Call s q id t ∧ Preserved s q id t := by
  have h := record.bounded
  have pos := positive q
  have smaller {n : Nat} (le : n ≤ size qs) : n < Usize.max := by omega
  cases q with
  | word text =>
    obtain ⟨id,t,get,ok⟩ := word s text (Vocabulary.built run.built) (smaller h.words)
    exact ⟨id,t,.word get,ok⟩
  | expression e span =>
    obtain ⟨id,t,get,ok⟩ := expression s e span (smaller h.nodes) (smaller h.links)
    exact ⟨id,t,.expression get,ok⟩
  | rows xs =>
    obtain ⟨id,t,get,ok⟩ := rows s xs (smaller h.rows)
    exact ⟨id,t,.rows get,ok⟩
  | patterns xs =>
    obtain ⟨id,t,get,ok⟩ := patterns s xs (smaller h.patterns)
    exact ⟨id,t,.patterns get,ok⟩
  | level l =>
    obtain ⟨id,t,get,ok⟩ := level s l (smaller h.patterns) (smaller h.parents)
    exact ⟨id,t,.level get,ok⟩
  | named l ns =>
    obtain ⟨id,t,get,ok⟩ := named s l ns (smaller h.patterns) (smaller h.parents)
    exact ⟨id,t,.named get,ok⟩
  | builtin b =>
    obtain ⟨id,t,get,ok⟩ := builtin s b (smaller h.bodies) (smaller h.identity)
    exact ⟨id,t,.builtin get,ok⟩
  | algorithm a =>
    have members := h.members
    have access := h.access
    simp only [charge] at room
    obtain ⟨id,t,get,ok⟩ := algorithm s a (smaller h.bodies) (smaller h.identity)
      (by omega) (by omega)
    exact ⟨id,t,.algorithm get,ok⟩

theorem constructed (qs : List Request) (space : size qs ≤ Usize.max) :
    ∃ ids s, Calls qs ids s ∧ Record qs ids s := by
  induction qs using List.reverseRecOn with
  | nil =>
    obtain ⟨s,start,blank⟩ := first
    exact ⟨[],s,.start start,.initial blank⟩
  | append_singleton qs q ih =>
    have count : size (qs ++ [q]) = size qs + charge q := by simp [size,Nat.add_assoc]
    rw [count] at space
    obtain ⟨ids,s,run,ok⟩ := ih (by omega)
    obtain ⟨id,t,call,step⟩ := next run ok q space
    exact ⟨ids ++ [id],t,.next run call,.next ok step⟩

end RustM4.Host.Input
