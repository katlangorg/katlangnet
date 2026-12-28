import Relations.M4.DeclarationOrder
import Proofs.M4.WalkSize

/-! The structural height derivation covers every ordinary edge, even
when several edges have the same destination. It gives a finite expanded
size independently of the declaration order or the validation run. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph
open Admit.Walk (Table)

variable {g : graph.Graph} {d : Network} {p : Part} {e : Arc}

private theorem nextKind {es : List Arc} (first : simple p) (kids : Children g true p es)
    (edge : e ∈ es) : simple e.part ∨ ∃ i, e.part = .Body i := by
  cases kids with
  | body | level | patterns | head => cases first
  | rows =>
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp edge
    exact .inl trivial
  | @expr n expr xs _ _ =>
    generalize expr.term = term at edge
    cases term <;> simp only [termEdges,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at edge
    case Block => subst e; exact .inr ⟨_,rfl⟩
    case Capture => subst e; exact .inl trivial
    case List => subst e; exact .inl trivial
    case Call => rcases edge with rfl|rfl <;> exact .inl trivial
    case Select => rcases edge with rfl|rfl <;> exact .inl trivial
    case Dot => rcases edge with rfl|rfl|⟨_,_,rfl⟩ <;> exact .inl trivial
    all_goals
      obtain ⟨_,_,rfl⟩ := edge
      exact .inl trivial

theorem nextSimple (table : Table g d) (empty : g.bodies.val = [])
    (plain : simple p) (here : p ∈ d.nodes) (edge : e ∈ d.children p) : simple e.part := by
  rcases nextKind plain (table.read _ here) edge with ok|⟨i,body⟩
  · exact ok
  have found := table.read _ (table.closed _ here _ edge)
  rw [body] at found
  generalize d.children (.Body i) = arcs at found
  cases found with
  | body read => simp [empty] at read

theorem Counted.exists_size (table : Table g d) (empty : g.bodies.val = [])
    (here : p ∈ d.nodes) (plain : simple p) : ∃ n, Counted g p n := by
  obtain ⟨a,_,all⟩ := table.below
  have fits := (all _ here).2.1
  generalize 300 = h at fits
  induction fits with
  | @node p h _ _ _ ih =>
    have one : ∀ e : Arc, ∃ n, e ∈ d.children p → Counted g e.part n := by
      intro e
      by_cases edge : e ∈ d.children p
      · have member := (all _ here).2.2.mem_iff.mp edge
        obtain ⟨n,size⟩ := ih e member (table.closed _ here _ edge)
          (nextSimple table empty plain here edge)
        exact ⟨n,fun _ => size⟩
      exact ⟨0,fun h => (edge h).elim⟩
    let weight := fun e => Classical.choose (one e)
    exact ⟨_,.node weight plain (table.read p here) (fun e => Classical.choose_spec (one e))⟩

end RustM4.HostRules
