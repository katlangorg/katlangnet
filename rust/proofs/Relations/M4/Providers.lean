import Relations.M4.Targets
import Relations.M4.IndexLayout

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

def Depth (g : graph.Graph) (n : graph.Node) (d : Nat) : Prop :=
  ∃ h ns, Path g n h ns ∧ ns.length + 1 = d

def record (vs : List Provider) (n : graph.Node) : Open → List Provider
  | .Provider i => if i ∈ vs.map Provider.key then vs else vs ++ [⟨n,i⟩]
  | _ => vs

def finished (closed : Bool) : Open → Bool
  | .Pending => false
  | _ => closed

/-- A new provider is indexed for this owner only. The other tables,
including declarations for all names, survive the insertion. -/
def Posted (i : graph.Instance) (vs : List Provider) (f : Facts) (x : Open) (t : Facts) : Prop :=
  match x with
  | .Provider key =>
      if key ∈ vs.map Provider.key then t = f
      else t = {f with offers := {f.offers with provided := t.offers.provided}} ∧
        ∀ j k, Entry t.offers.provided j k () ↔
          Entry f.offers.provided j k () ∨ (j = i ∧ k = key)
  | _ => t = f

inductive Group (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) : Facts → List graph.Node →
    List Provider → Bool → Facts → List Provider → Bool → Prop
  | empty {f vs closed} : Group g s i f [] vs closed f vs closed
  | next {f t v u vs ys n ns x closed done} (path : Target g s f n x t)
      (posted : Posted i vs t x v)
      (rest : Group g s i v ns (record vs n x) (finished closed x) u ys done) :
      Group g s i f (n::ns) vs closed u ys done

structure Providers (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance)
    (ns : List graph.Node) (t : Facts) : Prop where
  published : ∃ u a, ∃ vs : alloc.vec.Vec Provider, ∃ closed, f.summaries.val[i.val]? = some a ∧
    Group g s i f ns [] true u vs.val closed ∧ (vs.val.map Provider.key).Nodup ∧
    t.summaries.val = u.summaries.val.set i.val {a with providers := vs, closed} ∧
    t = {u with summaries := t.summaries}
  indexed : IndexLayout t.offers.provided

end RustM4.Lookup
