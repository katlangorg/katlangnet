import Proofs.M4.SourceFallbackCosts

/-! The handles visited by a copy consist of the discovery roots
and the additional fallback positions. A block can only come from
the former. Its body occurs among the balanced requests. -/

namespace RustM4.Clauses.CopyWalk.Pool

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceAdmission.SourceBranches.Expansion

def domain (rs : List Record) := (rs.map Record.head).flatMap bodies

def expressions (g : graph.Graph) (rs : List Record) :=
  (rs.map Record.head).flatMap fun j => nodes j ++ extra g j

variable {g : graph.Graph} {rs : List Record} {xs : List Job}

theorem contains_body {i : graph.Instance} (hit : .body i ∈ rs.map Record.head) :
    i ∈ domain rs :=
  List.mem_flatMap.mpr ⟨_,hit,List.mem_singleton_self _⟩

theorem child_body (bal : Balance rs xs) {r : Record} (hit : r ∈ rs)
    {i : graph.Instance} (edge : .body i ∈ r.below) : i ∈ domain rs :=
  contains_body (bal.symm.subset (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,hit,edge⟩)))

theorem covered_nodes (bal : Balance rs xs) (source : ∀ r ∈ rs, Written g r)
    (valid : ReadFallbacks g) (n : graph.Node) (mem : n ∈ expressions g rs) :
    ∃ e es, g.nodes.val[n.val]? = some e ∧ Ownership.children g e.term = some es ∧
      (∀ i, e.term = .Block i → i ∈ domain rs) ∧ down g n = es.map Prod.fst := by
  obtain ⟨j,head,part⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp part with before | more
  · obtain ⟨r,hit,rfl⟩ := List.mem_map.mp head
    cases source r hit with
    | body => simp [nodes] at before
    | @row k e es get order =>
      have same : (expression k es e.term).head = .row k := by cases e.term <;> rfl
      rw [same] at before
      cases List.mem_singleton.mp before
      refine ⟨e,es,get,order,?_,by simp [down,edges,get,order]⟩
      intro i form
      apply child_body bal hit
      rw [form]
      exact List.mem_singleton_self _
  obtain ⟨e,get,body⟩ := extra_term valid more
  rcases body with ⟨_,form⟩ | ⟨_,_,_,form⟩
  all_goals
    have readEdges : ∃ es, Ownership.children g e.term = some es := by
      rw [form]
      exact ⟨_,rfl⟩
    obtain ⟨es,order⟩ := readEdges
    refine ⟨e,es,get,order,?_,by simp [down,edges,get,order]⟩
    intro _ block
    rw [form] at block
    cases block

end RustM4.Clauses.CopyWalk.Pool
