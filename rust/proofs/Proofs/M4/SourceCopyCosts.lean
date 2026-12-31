import Proofs.M4.SourceCopyPrice
import Proofs.M4.SourceCopyBudget

/-! A bound in terms of stored occurrences. Each expression needs
a visit and a leave. Each body needs a reach, an enter, a close and
up to two fresh row lists. Pay for the properties at entry and again
at close, and for the arms at entry. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

/-- The input rows are the saved rows. A block starts a body, which
has its own place in the domain. Only expression operands contribute
to the occurrence count below a node. -/
structure Catalog (g : graph.Graph) (text : Slice materialization.Original) where
  domain : List graph.Instance
  expressions : List graph.Node
  roots : graph.Instance → List graph.Node
  children : graph.Node → List graph.Node
  properties : graph.Instance → Nat
  arms : graph.Instance → Nat
  bodies : ∀ i ∈ domain, ∃ a o u v,
    g.bodies.val[i.val]? = some a ∧ text.val[i.val]? = some o ∧
    g.rows.val[o.opens.val]? = some u ∧ g.rows.val[o.output.val]? = some v ∧
    (∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p) ∧
    nested_bodies g a ⊆ domain ∧ roots i = u.val ++ v.val ∧
    properties i = a.properties.val.length ∧ arms i = a.arms.val.length
  nodes : ∀ n ∈ expressions, ∃ e es, g.nodes.val[n.val]? = some e ∧
    Ownership.children g e.term = some es ∧ (∀ i, e.term = .Block i → i ∈ domain) ∧
    children n = es.map Prod.fst
  supply : (domain.flatMap roots ++ expressions.flatMap children).Subperm expressions

namespace Catalog

variable {g : graph.Graph} {text : Slice materialization.Original}

def space (c : Catalog g text) :=
  (2 * c.expressions.length : Nat) + 5 * c.domain.length +
    2 * (c.domain.map c.properties).sum + (c.domain.map c.arms).sum

private def cost (c : Catalog g text) (f : graph.Node → Nat) : Step → Nat
  | .Visit n => 2 * f n - 1
  | .Leave _ => 0
  | .Close i => c.properties i + 2
  | .Body i => (2 * ((c.roots i).map f).sum : Nat) + 2 * c.properties i + c.arms i + 3

variable {c : Catalog g text} {f : graph.Node → Nat} {seen : List graph.Node}

private theorem visits (prices : Prices c.children (c.domain.flatMap c.roots) c.expressions f seen)
    {xs : List graph.Node} (inside : xs ⊆ seen) :
    work (cost c f) (xs.map materialization.copy.Task.Visit) = 2 * (xs.map f).sum := by
  induction xs with
  | nil => simp [work]
  | cons n xs ih =>
    have pos := (prices.valid n (inside List.mem_cons_self)).2
    have tail := ih (fun {_} m => inside (List.mem_cons_of_mem _ m))
    simp only [work,List.map_cons,List.sum_cons,cost] at tail ⊢
    omega

private theorem reserve_bound (c : Catalog g text) (f : graph.Node → Nat)
    (xs : List graph.Instance) :
    reserve (cost c f) xs = (2 * ((xs.flatMap c.roots).map f).sum : Nat) + 5 * xs.length +
      2 * (xs.map c.properties).sum + (xs.map c.arms).sum := by
  induction xs with
  | nil => simp [reserve]
  | cons i xs ih =>
    simp only [reserve,List.map_cons,List.sum_cons,cost,List.flatMap_cons,List.map_append,
      List.sum_append,List.length_cons] at ih ⊢
    omega

theorem budget (c : Catalog g text) :
    ∃ b : Budget g text, b.domain = c.domain ∧ reserve b.cost b.domain ≤ c.space := by
  obtain ⟨f,seen,prices⟩ := price_rows c.supply
  refine ⟨⟨c.domain,seen,cost c f,?_,?_⟩,rfl,?_⟩
  · intro i mem
    obtain ⟨a,o,u,v,read,saved,left,right,get,sub,roots,props,arms⟩ := c.bodies i mem
    have rows : u.val ++ v.val ⊆ seen := by
      intro n hit
      exact prices.roots (List.mem_flatMap.mpr ⟨i,mem,by rwa [roots]⟩)
    refine ⟨a,o,u,v,read,saved,left,right,get,sub,rows,?_,?_⟩
    · have step := visits prices rows
      rw [bodyTasks,←List.map_append]
      simp only [work,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
        cost,props,arms,roots] at step ⊢
      omega
    simp only [row_slots,cost,props]
    split_ifs <;> omega
  · intro n mem
    obtain ⟨e,es,get,read,blocks,kids⟩ := c.nodes n (prices.used mem)
    obtain ⟨sub,eq⟩ := prices.valid n mem
    rw [kids] at sub eq
    refine ⟨e,es,get,read,blocks,fun y hit => sub (List.mem_map.mpr ⟨y,hit,rfl⟩),?_⟩
    have step := visits prices sub
    have tasks : nodeTasks n es = ((es.map Prod.fst).map materialization.copy.Task.Visit).reverse ++ [.Leave n] := by
      simp only [nodeTasks,List.map_map,Function.comp_def]
    rw [tasks]
    simp only [work,List.map_append,List.sum_append,List.map_reverse,List.sum_reverse,
      List.map_singleton,List.sum_singleton,cost] at step ⊢
    omega
  · change reserve (cost c f) c.domain ≤ space c
    rw [reserve_bound,space]
    have := prices.bound
    omega

end Catalog
end RustM4.Clauses.CopyWalk
