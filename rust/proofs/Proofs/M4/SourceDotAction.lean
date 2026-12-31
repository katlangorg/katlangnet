import Proofs.M4.SourceDotDispatch

/-! A postfix dot places the next postfix step below any arguments.
A recovered receiver can stay in the result register. A completed
call instead puts its own result there and carries the old paths. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {w : Driver.SourceFile} {p q : Parser} {s : katlang_kernel.parser.Stack}
  {xs : List Action} {n : raw.Node}

private theorem next_row (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Postfix),s))
    (pending : Machine.Pending s xs)
    (work : Machine.Pending q.stack (.Expr .Postfix :: xs))
    (tables : q.declarations = p.declarations)
    (shape : q.tree = {p.tree with bundles := q.tree.bundles,nodes := q.tree.nodes})
    (lists : p.tree.bundles.val <+: q.tree.bundles.val)
    (last : q.result = some n) (prior : Frontier q.tree (.row n :: parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers q.tree (.row n :: parked p xs) ∧ Routed (.Expr .Postfix :: xs)) :
    Active q := by
  have stable := parked_before (q := q) seen pop pending (by rw [tables])
    (by rw [shape]) (by rw [shape]) lists
  have same : jobs q (.Expr .Postfix :: xs) = .row n :: parked p xs := by
    rw [←stable]
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels,last]
  exact ⟨_,work,by rw [Roots,same]; exact ⟨prior,clean⟩⟩

theorem postfix_dot {u : Parser} {r : reader.Reader} {dot : lexer.Token}
    (seen : ParserRoom.Reached w p) (running : p.input.stopped = false)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Postfix),s))
    (pending : Machine.Pending s xs)
    (prior : Frontier p.tree (.row n :: parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (.row n :: parked p xs) ∧ Routed (.Expr .Postfix :: xs))
    (last : p.result = some n)
    (push : Parser.expression {p with stack := s} .Postfix = .ok u)
    (call : expression.Parser.dot {u with input := r} n dot = .ok q)
    (live : q.input.stopped = false) : Active q := by
  have savedStep := push
  rw [Parser.expression] at push
  obtain ⟨v,save,push⟩ := returned push
  cases Result.ok_injective push
  have stack := Targets.pushed pending save
  let m := {p with stack := v,input := r}
  rcases dot_paths call with ⟨_,rfl⟩ | empty | ⟨field,k,t,supply,named,route,after⟩
  · exact next_row seen pop pending stack rfl rfl List.prefix_rfl last prior clean
  · obtain ⟨work,decls,get,shape,nodes,front,_⟩ :=
      source_dot_fallback (p := m) (xs := .row n :: parked p xs) prior empty
    change q.tree = {p.tree with nodes := q.tree.nodes} at shape
    refine next_row seen pop pending (by rw [work]; exact stack) decls (by rw [shape])
      (by rw [shape]) (get.trans last) front ?_
    intro h
    obtain ⟨paths,rest⟩ := clean h
    exact ⟨paths.extend (reached_indices seen) (by rw [shape]) (by rw [shape]) nodes,rest⟩
  obtain ⟨frames,tables,shape,_,roots,carry⟩ :=
    dot_arguments (p := m) (xs := parked p xs) prior named route
  have ok := dot_indices seen running pop savedStep named shape
  rcases after with args | finish
  · refine postfix_lists seen pop pending (by rw [frames]; exact stack)
      shape tables ok roots ?_ args live
    exact fun h => ⟨carry (clean h).1,(clean h).2⟩
  obtain ⟨work,decls,tree,lists,_,j,get,front,transfer⟩ :=
    dot_finish (p := m) (xs := parked p xs) prior named route ok finish live
  exact next_row seen pop pending (by rw [work]; exact stack) decls tree lists get front
    fun h => ⟨transfer (clean h).1,(clean h).2⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
