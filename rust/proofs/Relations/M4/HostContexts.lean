import Relations.M4.HostRules

/-! The contexts that the last admission stage meets, and the room that
its tables need. A shared part can occur in exponentially many contexts.
The stage keeps one row for each pair of a part and a context, so the
number of these pairs has to fit in a machine word. A submission without
an alias has only the empty context. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

/-- The occurrences that the rules visit. -/
inductive Seen (g : graph.Graph) (keep : graph.Instance → Bool) (root : Part) : Frame → Prop where
  | root : Seen g keep root ⟨root,[],none⟩
  | under {f cs c} : Seen g keep root f → Below g keep f cs → c ∈ cs → Seen g keep root c

/-- A body occurs in this context. -/
def Occurs (g : graph.Graph) (keep : graph.Instance → Bool) (root : Part) (i : graph.Instance)
    (p : Path) : Prop := ∃ n, Seen g keep root ⟨.Body i,p,n⟩

/-- The bodies shown by a supplied parent and its own parents, innermost
first. -/
inductive Climb (g : graph.Graph) : Option graph.Parent → List graph.Instance → Prop where
  | root : Climb g none []
  | level {q v a vs} : g.levels.val[q.val]? = some v → body g v.view = some a →
      Climb g a.parent vs → Climb g (some q) (v.view::vs)

end RustM4.HostRules
