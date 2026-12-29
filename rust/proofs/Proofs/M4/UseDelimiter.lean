import Proofs.M4.UseFresh

/-! Scheduling a delimiter allocates an output, a body and its
open list. Ordinary edges predate both new bundles. Only the group
callback can reuse a block from its output rows. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (Growth Extension reserved future waiting slots Sound)
variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

variable {id : raw.Body} {braced : Bool}

def Input (z : Space) : expression.Delimited → Prop
  | .Arguments s | .Trailing s => z.supply s
  | .Group | .Block => True

private theorem delimiter_growth (make : raw.Tree.bundle a = .ok (out,b))
    (alloc : raw.Tree.body b out braced = .ok (id,c)) :
    Extension a c ∧ c.nodes = a.nodes ∧ c.links = a.links ∧
      ∃ v, c.bundles.val[b.bundles.val.length]? = some v ∧ v.val = [] := by
  obtain ⟨step,_,_,_⟩ := Blocks.bundle make
  obtain ⟨nodes,links,bodies⟩ := bundle_tables make
  obtain ⟨grow,_⟩ := Blocks.body alloc
  refine ⟨⟨⟨by rw [←bodies];exact grow.size,step.bundles.trans grow.bundles,?_,?_,?_⟩,
    grow.fixed.trans step.fixed,?_⟩,?_⟩
  · intro j e h
    exact grow.nodes j e (step.nodes j e h)
  · intro j s hit
    exact grow.outputs j s (by rwa [bodies])
  · intro t h
    rcases grow.opens t h with ⟨s,m,eq⟩ | fresh
    · exact .inl ⟨s,by rwa [bodies] at m,eq⟩
    exact .inr ⟨step.bundles.trans fresh.1,fresh.2⟩
  · intro k low
    exact (grow.previous k (low.trans_le step.bundles)).trans (step.previous k low)
  rw [raw.Tree.body] at alloc
  obtain ⟨⟨_,_⟩,openList,alloc⟩ := returned alloc
  obtain ⟨_,eq,_,blank⟩ := Blocks.bundle openList
  rw [eq] at blank
  obtain ⟨n,l,_⟩ := bundle_tables openList
  obtain ⟨_,_,alloc⟩ := returned alloc
  cases Result.ok_injective alloc
  exact ⟨n.trans nodes,l.trans links,blank⟩

theorem Safe.delimiter (ok : Safe ⟨a,xs,[]⟩) (make : raw.Tree.bundle a = .ok (out,b))
    (alloc : raw.Tree.body b out braced = .ok (id,c)) {kind} (start : layout.Index)
    (inputs : Input ⟨a,xs,[]⟩ kind) :
    Safe ⟨c,.Expr (.Body kind id start) :: xs,[]⟩ := by
  let e : Action := .Expr (.Body kind id start)
  obtain ⟨valid,empty,free⟩ := Blocks.new_rows make ok.sound
  obtain ⟨_,index,_,_⟩ := Blocks.bundle make
  obtain ⟨step,pos,_,scope,read,output,opens,added⟩ := Blocks.body alloc
  obtain ⟨grow,nodes,links,list,get,blank⟩ := delimiter_growth make alloc
  obtain ⟨_,_,bodies⟩ := bundle_tables make
  have after := Blocks.enter valid empty free alloc kind start
  obtain ⟨vec,hit,none⟩ := empty.blank
  have dest := (step.previous _ (List.getElem?_eq_some_iff.mp hit).choose).trans hit
  have zero : Blocks.rows c out.val = [] := by simp [Blocks.rows,dest,none]
  have mv : Move ⟨a,xs,[]⟩ ⟨c,e :: xs,[]⟩ := by
    apply new_limits grow ok.sound
    · cases kind <;> simp [e,waiting,future,reserved,read,output,zero] <;> simp [pos,bodies]
    cases kind <;> simp [e,reserved,read,output,index]
  have value : kind ≠ .Group → Space.body ⟨c,e :: xs,[]⟩ id.val := by
    intro ne
    apply scope_output alloc
    refine ⟨?_,vec,dest,by simp [none]⟩
    change out.val ∉ slots c (e :: xs)
    rw [Blocks.slots_cons,step.toGrowth.slots_eq valid]
    cases kind <;> first | contradiction | simp [e,reserved,free]
  apply Progress.safe (z := ⟨a,xs,[]⟩)
  apply ok.update mv after
  · intro _ h;exact .inl (by rwa [nodes] at h)
  · intro l h _ m;exact .inl ⟨l,by rwa [links] at h,m⟩
  · intro t h
    have idle := (after.opens _ h).2
    rw [added] at h
    rcases List.mem_append.mp h with old | new
    · exact .inl ⟨_,by rwa [bodies] at old,rfl⟩
    cases List.mem_singleton.mp new
    exact .inr ⟨idle,list,by rw [opens];exact get,by simp [blank]⟩
  · intro _ h;exact .inl (by rwa [grow.fixed] at h)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | old
  · right
    cases kind with
    | Group => trivial
    | Block => exact value (by intro h;cases h)
    | Arguments | Trailing => exact ⟨mv.supply inputs,value (by intro h;cases h)⟩
  exact .inl old

end RustM4.ParserRoom.Uses
