import Relations.M4.ScanSpace
import Proofs.M4.HostStorage

/-! A registered level is stored in the suffix after the submitted
algorithm range at exactly the offset of its handle. This derivation
also fixes the total number of name slots after registration. -/

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2 ParentGraph

variable {g : graph.Graph} {n : Nat}

open Registration

variable {t : graph.Graph} {xs : Parents} {a b : Accesses}
    {l : host.Level} {ps : graph.Patterns}

private theorem another (add : Adds g a l ps t b) (old : PrivateViews g n)
    (len : g.bodies.val.length = n + g.levels.val.length) :
    PrivateViews t n ∧ t.bodies.val.length = n + t.levels.val.length ∧
    cells t = cells g + 2 ∧ Admit.Walk.total t = Admit.Walk.total g + l.declarations.val.length := by
  obtain ⟨k,id,ids,_,slot,entry,row,indices,_⟩ := add.entry
  have patterns : t.patterns = g.patterns := (congrArg graph.Graph.patterns add.frame).trans rfl
  have rows : t.rows = g.rows := (congrArg graph.Graph.rows add.frame).trans rfl
  have nodes : t.nodes = g.nodes := (congrArg graph.Graph.nodes add.frame).trans rfl
  have length : ids.val.length = l.declarations.val.length := by
    simpa using congrArg List.length indices
  refine ⟨?_,by simp [entry,row,len,Nat.add_assoc],?_,?_⟩
  · intro j u read
    rw [entry] at read
    by_cases h : j < g.levels.val.length
    · rw [List.getElem?_append_left h] at read
      obtain ⟨index,v,get,kind⟩ := old _ _ read
      exact ⟨index,v,by rw [row,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]; exact get,kind⟩
    rw [List.getElem?_append_right (by omega)] at read
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    simp only [List.length_singleton] at bound
    have atEnd : j = g.levels.val.length := by omega
    rw [atEnd,Nat.sub_self] at read
    cases Option.some.inj read
    refine ⟨slot.trans (len.trans (by rw [atEnd])),view g.next_identity l ps ids,?_,rfl⟩
    simp [row,slot]
  · simp only [cells,entry,row,patterns,rows,nodes,List.length_append,List.length_singleton]
    omega
  simp [Admit.Walk.total,row,view,length]

theorem private_views (pack : Packed g a xs t b) (old : PrivateViews g n)
    (len : g.bodies.val.length = n + g.levels.val.length) :
    PrivateViews t n ∧ cells t = cells g + 2 * xs.length ∧
      Admit.Walk.total t = Admit.Walk.total g + count xs := by
  induction pack with
  | nil => exact ⟨old,by simp,by simp [count]⟩
  | more step _ ih =>
    obtain ⟨current,size,change,delta⟩ := another step old len
    obtain ⟨views,slots,total⟩ := ih current size
    refine ⟨views,?_,?_⟩
    · rw [slots,change,List.length_cons]
      omega
    rw [total,delta]
    simp [count,Nat.add_assoc]

theorem registered_space {s : host.Submission} (fresh : Registered s)
    (pack : Packed s.arena a s.parents.val t b) (space : ScanSpace s) :
    PrivateViews t s.arena.bodies.val.length ∧ 2 * cells t + 2 ≤ Usize.max ∧
    Admit.Walk.total t ≤ Usize.max := by
  have empty : s.arena.levels.val = [] := fresh
  obtain ⟨views,slots,total⟩ := private_views (n := s.arena.bodies.val.length) pack
    (by simp [PrivateViews,empty]) (by simp [empty])
  exact ⟨views,by rw [slots];exact space.vertices,by rw [total];exact space.names⟩

end RustM4.Host.Storage
