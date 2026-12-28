import Relations.M4.LevelsOpen

/-! Storage obligations for the two indexes used to consult open declarations.
The declaration index may include bodies that do not supply a public member.
Only the intersection with the providers of the present level is inspected. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

def keys (a : Summary) := a.providers.val.map Provider.key

structure Intersection (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance)
    (n : graph.Name) (a : Summary) (v : alloc.vec.Vec graph.Instance) : Prop where
  read : f.offers.declaring.val[n.val]? = some v
  unique : (keys a).Nodup
  distinct : v.val.Nodup
  opened : ∀ k, Entry f.offers.provided i k () ↔ k ∈ keys a
  includes : ∀ k ∈ keys a, ∀ m, Shown g s f k n (some m) → k ∈ v.val

structure OpenIndex (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Name) : Prop where
  levels : ∀ i a, f.summaries.val[i.val]? = some a →
    ∃ v, Intersection g s f i n a v
  recorded : ∀ i r, Entry f.offers.answers i n r → Tier g s f i n r

/-- Each level can cost one visit and one read for each declaring body.
The scan may end earlier at two providers, or use a previously recorded answer. -/
def scanBound (f : Facts) (n : graph.Name) : Nat :=
  1 + ((f.offers.declaring.val[n.val]?).map (fun v => v.val.length)).getD 0

end RustM4.Lookup
