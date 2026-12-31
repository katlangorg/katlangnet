import Proofs.M4.Index

/-! `Copies.chain` writes the tail of a comparison again for its copy.
Each link keeps its operator and place, and its operand goes through the
same lookup as any other node. An operand without a copy stays, and an
operand that occurs twice is looked up twice. The new tail always takes
the next slot of the table. A handle that names no tail gives an empty
one, and handle zero is read like every other handle. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

/-- An aligned index decides every lookup, so `node` always returns. -/
private theorem looked {c : Copies} (aligned : Ownership.Aligned c.nodes) (n : graph.Node) :
    ∃ m, Copies.node c n = .ok m := by
  obtain ⟨o,get,_⟩ := Ownership.indexed aligned n 0#usize
  refine ⟨o.getD n,?_⟩
  change Aeneas.Std.bind (scope.Index.get c.nodes n 0#usize) _ = _
  rw [get,bind_ok]
  cases o <;> rfl

/-- The loop returns behind any finished prefix. The prefix and the unread
links fit in one vector together, so no push can fail. -/
private theorem linked {c : Copies} (aligned : Ownership.Aligned c.nodes)
    {it : Iter graph.Link} {xs : List graph.Link} {out : Vec graph.Link}
    (rest : Rest it xs) (fits : out.val.length + xs.length ≤ Usize.max) :
    ∃ v ys, Copies.chain_loop it c out = .ok v ∧ v.val = out.val ++ ys ∧
      List.Forall₂ (fun x y : graph.Link => y.op = x.op ∧
        Copies.node c x.operand = .ok y.operand) xs ys := by
  induction xs generalizing it out with
  | nil =>
    rw [Copies.chain_loop,exhausted rest,bind_ok]
    exact ⟨out,[],rfl,by simp,.nil⟩
  | cons x xs ih =>
    rw [List.length_cons] at fits
    obtain ⟨j,next,left⟩ := more rest
    obtain ⟨n,copy⟩ := looked aligned x.operand
    obtain ⟨w,push,eq⟩ := RustM2.push out {x with operand := n} (by omega)
    obtain ⟨v,ys,run,all,pairs⟩ := ih (out := w) left (by simp [eq]; omega)
    refine ⟨v,{x with operand := n}::ys,?_,by simp [all,eq],.cons ⟨rfl,copy⟩ pairs⟩
    rw [Copies.chain_loop,next]
    simpa only [bind_ok,uncurry_apply_pair,copy,push] using run

/-- Copying a tail returns the next free handle and appends one vector to
the table of links. That vector repeats the links behind the old handle in
order, each with its own operator and the answer of the lookup for its
operand. Nothing else in the graph changes. -/
theorem source_copy_chain {g : graph.Graph} {r : graph.Chain} {c : Copies}
    (aligned : Ownership.Aligned c.nodes)
    (room : g.links.val.length < Usize.max) :
    ∃ k h, Copies.chain c g r = .ok (k,h) ∧ k.val = g.links.val.length ∧
      h = {g with links := h.links} ∧
      ∃ ns, h.links.val = g.links.val ++ [ns] ∧
        List.Forall₂ (fun x y : graph.Link => y.op = x.op ∧
          Copies.node c x.operand = .ok y.operand)
            ((g.links.val[r.val]?.map (·.val)).getD []) ns.val := by
  cases read : g.links.val[r.val]? with
  | none =>
    obtain ⟨v,push,eq⟩ := RustM2.push g.links (alloc.vec.Vec.new _) room
    refine ⟨_,{g with links := v},?_,alloc.vec.Vec.len_val _,rfl,_,eq,.nil⟩
    change Aeneas.Std.bind (core.slice.Slice.get _ _ r) _ = _
    simp only [fetch,deref_val,read,push,bind_ok]
  | some items =>
    obtain ⟨ns,ys,run,all,pairs⟩ := linked aligned (out := alloc.vec.Vec.new _)
      (rest_start (alloc.vec.Vec.deref items)) (by simp)
    obtain ⟨v,push,eq⟩ := RustM2.push g.links ns room
    refine ⟨_,{g with links := v},?_,alloc.vec.Vec.len_val _,rfl,_,eq,by simpa [all] using pairs⟩
    change Aeneas.Std.bind (core.slice.Slice.get _ _ r) _ = _
    simp only [fetch,deref_val,read,core.slice.Slice.iter,run,push,bind_ok]

end RustM4.Clauses
