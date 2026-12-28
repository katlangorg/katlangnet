import Relations.M4.DataRoot

/-! A sufficient bound for the expression and row fragment. The derivation
counts every stack visit, including the visit after the last child. Both a
first visit and a shared visit must fit the bound. There are no alias
environments to construct when the graph contains no bodies. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

inductive Travel (g : graph.Graph) : List PendingPart → Nat → Prop where
  | done {n} : Travel g [] n
  | enter {p xs n} : simple p → Travel g xs n → Travel g (.more p 0#usize :: xs) n →
      Travel g (.enter p :: xs) (n+1)
  | last {p xs n es} {j : Usize} : Children g true p es → es[j.val]? = none → Travel g xs n →
      Travel g (.more p j :: xs) (n+1)
  | child {p xs n es} {j k : Usize} {e : Arc} : simple p → Children g true p es → es[j.val]? = some e →
      k.val = j.val + 1 → Travel g (.enter e.part :: .more p k :: xs) n →
      Travel g (.more p j :: xs) (n+1)

/-- Size of the fully expanded expression. Repeated occurrences contribute
each time, even at two indices pointing to the same stored node. -/
inductive Counted (g : graph.Graph) : Part → Nat → Prop where
  | node {p es} (weight : Arc → Nat) : simple p → Children g true p es →
      (∀ e ∈ es, Counted g e.part (weight e)) →
      Counted g p (2 + es.length + (es.map weight).sum)

structure ShortWalk (g : graph.Graph) (p : Part) : Prop where
  plain : g.bodies.val = []
  nodes : nodeUnits g ≤ 33554432
  links : linkUnits g ≤ 134217728
  cost : ∃ n, Counted g p n ∧
    n + 1 ≤ min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) ∧
    3 * n ≤ 16777216

def Stopped (g : graph.Graph) (e : host.Entry) (v : admission.Verdict) : Prop :=
  Exhausted g v ∧ ¬ ShortWalk g (Admit.start e) ∧
    (DataRoot g (Admit.start e) → PlainResult g (Admit.start e) v)

end RustM4.HostRules
