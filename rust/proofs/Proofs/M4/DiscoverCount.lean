import Proofs.M4.DiscoverSupply
import Proofs.M4.DiscoverEntry

/-! Obtain the forest from a count of body and node occurrences.
The inputs describe the stored syntax alone. A block points to
its body directly, with no child cursor. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership Configured

def expression (n : graph.Node) (es : List Ownership.Address) : graph.Term → Record
  | .Block b => ⟨.row n,[.body b],1⟩
  | _ => ⟨.row n,es.flatMap target,es.length + 2⟩

inductive Written (g : graph.Graph) : Record → Prop where
  | body {b : graph.Instance} {a} :
      g.bodies.val[b.val]? = some a → Written g ⟨.body b,contents g a,1⟩
  | row {n : graph.Node} {e es} :
      g.nodes.val[n.val]? = some e → children g e.term = some es →
      Written g (expression n es e.term)

variable {g : graph.Graph} {r : Record} {root : graph.Instance}

theorem Written.valid (safe : Absent.Readable g) (item : Written g r) : Valid g r := by
  intro k u lower
  cases item with
  | body read => exact ⟨_,.body read lower .empty,by simp⟩
  | @row n e es read order =>
    by_cases block : ∃ b, e.term = .Block b
    · obtain ⟨b,eq⟩ := block
      have inside : Compact g [nested n e.term] k u := by
        rw [eq] at lower ⊢
        exact lower
      rw [eq]
      exact ⟨_,.row read inside .empty,by simp⟩
    have parts : expression n es e.term = ⟨.row n,es.flatMap target,es.length + 2⟩ ∧
        nested n e.term = .rest n 0#usize := by
      cases eq : e.term
      case Block b => exact (block ⟨b,eq⟩).elim
      all_goals exact ⟨rfl,rfl⟩
    rw [parts.1] at lower ⊢
    obtain ⟨_,same,small⟩ := safe.terms e (List.mem_of_getElem? read)
    cases Option.some.inj (same.symm.trans order)
    have inside := cursors (i := 0#usize) read same small (by simp) lower
    rw [← parts.2] at inside
    exact ⟨u+1,by simpa [Nat.add_assoc] using Compact.row read inside Compact.empty,le_rfl⟩

def Counted (g : graph.Graph) (root : graph.Instance) (limit : Nat) :=
  ∃ rs rest, (∀ r ∈ rs, Written g r) ∧ Balance rs (.body root :: rest) ∧
    (rs.map Record.cost).sum ≤ limit

theorem Counted.forest {limit : Nat} (safe : Absent.Readable g)
    (bound : Counted g root limit) : ∃ k, Forest g [.body root] k ∧ k ≤ limit := by
  obtain ⟨rs,rest,written,balanced,low⟩ := bound
  obtain ⟨_,_,all,len,_⟩ := finite (fun r mem => (written r mem).valid safe) balanced
  obtain ⟨_,_,first,_,eq⟩ := Forest.split (xs := [.body root]) (ys := rest) all.forest
  exact ⟨_,first,by omega⟩

def Covered (g : graph.Graph) (root : graph.Instance) (limit : Nat) :=
  ∃ rs rest, (∀ r ∈ rs, Written g r) ∧ Balance rs (.body root :: rest) ∧ rs.length ≤ limit

theorem Covered.compact {limit : Nat} (safe : Absent.Readable g)
    (bound : Covered g root limit) : ∃ k u, Compact g [.body root] k u ∧ u ≤ limit := by
  obtain ⟨rs,rest,written,balanced,low⟩ := bound
  obtain ⟨_,_,all,_,slots⟩ := finite (fun r mem => (written r mem).valid safe) balanced
  obtain ⟨_,_,_,_,first,_,_,eq⟩ := Compact.split (xs := [.body root]) (ys := rest) all
  exact ⟨_,_,first,by omega⟩

end RustM4.SourceImage.Discovery
