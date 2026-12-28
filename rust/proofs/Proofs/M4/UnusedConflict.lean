import Proofs.M4.BooleanConflict
import Proofs.M4.DataAnswer

/-! The two entries below use the very same submission. The program
of two blocks has a declaration conflict. The boolean entry reaches
neither block. Its meter is still initialized from the entire graph. -/

namespace RustM4.Host.BooleanPair

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph HostRules
open scoped Classical

variable {s : host.Submission}

private abbrev flag : Part := .Expr 0#usize

private theorem solitary (h : Holds s) {d : Network} (table : Admit.Walk.Table s.arena d)
    (here : flag ∈ d.nodes) : d.children flag = [] :=
  children_same (table.read _ here) (h.branches true).yes

theorem Holds.unused (h : Holds s) : DataRoot s.arena flag := by
  intro d table here p reached
  have empty : destinations d flag = [] := by simp [destinations,solitary h table here]
  have same : p = flag := by
    induction reached with
    | here => rfl
    | next _ step ih => rw [ih,empty] at step; contradiction
  rw [same]
  trivial

private theorem payment (h : Holds s) {d : Network} (table : Admit.Walk.Table s.arena d)
    (here : flag ∈ d.nodes) :
    nodeUnits s.arena = 8 ∧ linkUnits s.arena = 9 ∧ FitsData s.arena flag := by
  have nodesAt : nodeUnits s.arena = 8 := by
    simp [nodeUnits,h.nodes,nodes,h.bodies,h.members,h.patterns]
  have linksAt : linkUnits s.arena = 9 := by
    simp [linkUnits,h.nodes,nodes,h.members,h.rows,bundles,unitRow,blocks,h.patterns,h.links]
  have leaf := solitary h table here
  have empty : destinations d flag = [] := by simp [destinations,leaf]
  have once : Tour d [] [flag] [flag] := by
    refine .enter (by simp) ?_
    rw [empty]
    exact .halt
  have unique : ¬Multiple d flag flag := by
    rintro ⟨_,walk,count⟩
    rw [walk.unique once] at count
    simp [empty] at count
  refine ⟨nodesAt,linksAt,d,[false,false,false],table,here,?_,?_⟩
  · exact .visit trivial (by simp) (by simp [unique]) (.close (by rw [leaf]; rfl) .endAt)
  · have := room
    simp [FitsBill,nodesAt,linksAt]
    omega

theorem unused_conflict :
    ∃ ids s, Input.Calls requests ids s ∧ Input.Record requests ids s ∧ Holds s ∧
      host.submit s (.Expression 4#usize) =
        .ok ⟨s.arena,s.access,.Expression 4#usize,.Refused ⟨.Declaration conflict,none⟩⟩ ∧
      nodeUnits s.arena = 8 ∧ linkUnits s.arena = 9 ∧ FitsData s.arena flag ∧
      host.submit s (.Expression 0#usize) =
        .ok ⟨s.arena,s.access,.Expression 0#usize,.Admitted⟩ := by
  obtain ⟨ids,s,run,record,h,failed⟩ := refused
  obtain ⟨cap,_⟩ := fits
  have compact := record.bounded.compact cap
  have words := record.bounded.words
  unfold Input.Room at cap
  have enough : s.arena.names.words.val.length < Usize.max := by omega
  have valid : WellFormed s (.Expression 0#usize) s.arena s.access := by
    refine ⟨h.valid,?_⟩
    simp [Bounds.Valid,Bounds.Starts,Bounds.Declarations,Bounds.Body,Bounds.Term,Bounds.Located,
      h.nodes,h.rows,h.patterns,h.links,h.bodies,h.members,h.access,nodes,bundles,body,Input.payload,
      procedure,unitRow,blocks]
  obtain ⟨_,_,packedAt,cases'⟩ := host_verdict _ _ (.Expression 0#usize) run.built compact
  rw [h.parents] at packedAt
  cases packedAt
  rcases cases' with ⟨bad,_⟩|⟨_,_,layout,here,next⟩
  · exact (bad valid).elim
  rcases next with ⟨bad,_⟩|⟨_,answer⟩
  · exact (bad (h.leaf layout here)).elim
  obtain ⟨⟨_,d,_,_,table,there,_⟩,_,accept,_⟩ := answer.data enough h.unused
  obtain ⟨count,edges,paid⟩ := payment h table there
  exact ⟨ids,s,run,record,h,failed,count,edges,paid,accept.mpr paid⟩

end RustM4.Host.BooleanPair
