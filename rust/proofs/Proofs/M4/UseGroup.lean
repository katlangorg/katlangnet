import Proofs.M4.UseEmit

/-! A group can publish its own body, capture the row bundle, or
copy an expression. In the last case the obsolete bundle is never
made ordinary while the returned block is eligible for adoption. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

variable {id : raw.Body} {start : layout.Index}

private theorem own_rows (ok : Safe ⟨a,.Expr (.Body .Group id start) :: xs,[]⟩)
    {s} (get : a.bodies.val[id.val]? = some s) : Space.bundle ⟨a,xs,[id.val]⟩ s.output := by
  obtain ⟨free,list,hit,valid⟩ := ok.release (out := s.output) (by simp [reserved,get])
  refine ⟨free,list,hit,fun n h => ⟨(valid n h).1,fun j m => ⟨((valid n h).2 j m).1,?_⟩⟩⟩
  have distinct := ok.sound.unique
  change (pool a (.Expr (.Body .Group id start) :: xs)).Nodup at distinct
  rw [pool_cons] at distinct
  have localUse := (List.nodup_append.mp distinct).1
  have one : (id.val :: rows a s.output.val).Nodup := by
    simpa [waiting,future,reserved,get] using localUse
  intro eq
  cases List.mem_singleton.mp eq
  apply (List.nodup_cons.mp one).1
  exact List.mem_flatMap.mpr ⟨list,by simp [hit],List.mem_flatMap.mpr ⟨n,h,m⟩⟩

theorem grouped {span} (ok : Safe ⟨a,.Expr (.Body .Group id start) :: xs,[]⟩)
    (call : raw.Tree.group a id span = .ok (n,b)) : Safe ⟨b,xs,direct b n⟩ := by
  rw [raw.Tree.group] at call
  obtain ⟨s,read,call⟩ := returned call
  have get := read_body read
  have dest : s.output.val ∈ reserved a (.Expr (.Body .Group id start)) := by
    simp [reserved,get]
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · have use := ok.transfer (v := [id.val]) (by simp [waiting,future])
    exact (use.safe.emit call ⟨s,get,own_rows ok get⟩ (fun _ m => m)).safe
  obtain ⟨_,_,call⟩ := returned call
  have releasedRow := ok.release dest
  split at call
  · exact (ok.pop.safe.emit call trivial (List.nil_subset _)).safe
  obtain ⟨o,onlyRow,call⟩ := returned call
  cases o
  · exact (ok.pop.safe.emit call releasedRow (List.nil_subset _)).safe
  obtain ⟨e,expr,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  case true => exact (ok.pop.safe.emit call releasedRow (List.nil_subset _)).safe
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have keep : block e.form ⊆ waiting a (.Expr (.Body .Group id start)) ++ [] := by
    intro i mem
    obtain ⟨v,hit,node⟩ := sole onlyRow
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,dest,List.mem_flatMap.mpr ⟨v,by simp [hit],?_⟩⟩
    exact List.mem_flatMap.mpr ⟨_,node,by simpa [direct,read_node expr] using mem⟩
  have mid := ok.transfer keep
  have edges := mid.toMove.children (ok.toIntact.read expr)
  exact (mid.safe.result call edges (fun _ m => m)).safe

end RustM4.ParserRoom.Uses
