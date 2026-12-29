import Relations.M4.FixedMiss

/-! MOD-10. The set of enclosing scopes that could acquire a name
before a pending clause is selected. The occurrence test is necessary.
A registered use may still be protected by a fixed structural route
or by an independent provider. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel «structure»

/-- All potential owners in lexical order, ending where no list is
provisional. A raw occurrence here does not assert an actual promotion. -/
inductive Candidates (s : scope.Scopes) (f : Facts) (key : graph.Name) :
    Option graph.Instance → List graph.Instance → Prop
  | endAt : Candidates s f key none []
  | outside {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region = 0#usize →
      Candidates s f key (some i) []
  | fixed {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.fixed_list = true → Candidates s f key (some i) []
  | includeOwner {i : graph.Instance} {l tail} : s.levels.val[i.val]? = some l →
      l.region ≠ 0#usize → l.fixed_list = false → Ownership.Entry f.candidates i key () →
      Candidates s f key l.parent tail → Candidates s f key (some i) (i::tail)
  | skipOwner {i : graph.Instance} {l tail} : s.levels.val[i.val]? = some l →
      l.region ≠ 0#usize → l.fixed_list = false → ¬ Ownership.Entry f.candidates i key () →
      Candidates s f key l.parent tail → Candidates s f key (some i) tail

/-- An ambiguity can be displaced from above the two providers.
An absence can be displaced starting at the use itself. -/
inductive Asked (s : scope.Scopes) (f : Facts) (key : graph.Name) (site : graph.Instance) :
    Option graph.Instance → List graph.Instance → Prop
  | missing {ids} : Candidates s f key (some site) ids → Asked s f key site none ids
  | providers {i : graph.Instance} {l ids} : s.levels.val[i.val]? = some l →
      Candidates s f key l.parent ids → Asked s f key site (some i) ids

/-- Edges for which retaining the structural decision prevents
a lexical use. This includes all four intrinsic misses. -/
def Protected : Route → Prop
  | .Extension _ | .Pending => False
  | .Declared _ | .BranchOnly _ | .Failure | .Intrinsic .. => True

end RustM4.FixedMiss
