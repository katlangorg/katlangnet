import Relations.M4.Intrinsic
import Proofs.M4.DotRoutes
import Proofs.M4.Consumers

/-! The declaration wins over any intrinsic, including Algorithm. Both
certain and possible misses select the same name rule. A separate set
of guards records where the imported exposure walk disagrees. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel «structure»

theorem permitted (f : Facts) (n : graph.Name) (gap : Miss) :
    ∃ r, queries.Facts.miss_route f n gap = .ok r ∧
      r = fallback f.prelude n gap ∧
      exposure.collect.reads_fallback r = .ok (ordinary f.prelude n) := by
  refine ⟨_,alternative f n gap,rfl,?_⟩
  rw [use_name]
  simp only [fallback,ordinary]
  split_ifs <;> simp_all [readsName]

/-- A branch-only name blocks extension dispatch on that edge. Even a
different name at the next edge sees the failed namespace and cannot
consult its own fallback. Both calls leave the change log untouched. -/
theorem failed_path {s : scope.Scopes} {f : Facts} {i : graph.Instance}
    {memberKey : graph.Name} (table : Ownership.Aligned s.properties)
    (branches : Ownership.Aligned f.branch_names)
    (missing : Ownership.Exact s.properties i memberKey none)
    (present : Ownership.Entry f.branch_names i memberKey ())
    (g : graph.Graph) (changes : solve.Changes) (next : graph.Name) :
    queries.Facts.dot f s (.Known i) memberKey = .ok (.BranchOnly i) ∧
    exposure.collect.reads_fallback (.BranchOnly i) = .ok false ∧
    queries.Facts.navigated f g (.BranchOnly i) changes = .ok (.Failure,changes) ∧
    queries.Facts.dot f s .Failure next = .ok .Failure ∧
    exposure.collect.reads_fallback .Failure = .ok false ∧
    queries.Facts.navigated f g .Failure changes = .ok (.Failure,changes) :=
  ⟨Dotted.run table branches (.branch missing present), by rw [use_name]; rfl, rfl,
    Dotted.run table branches .stop, by rw [use_name]; rfl, rfl⟩

namespace Difference

open KatLang KatLang.NavigationSourceDomain

/-- The two rows of F(k) declare public V = 1.k and return 0. The root reads F.V. The parser
stores the fallback even when dispatch can never use it. -/
def program (key : String) (boxed : Bool) : Expr :=
  let dot : Expr := .dotMember (.num 1) key (.param key) none
  let v := alg [] [] [] [if boxed then .listLiteral [dot] else dot]
  let f := alg [key] [] [publicProp "V" v] [.num 0]
  .algorithmExpr (alg [] [] [privateProp "F" f] [.dotCall (.resolve "F") "V" none])

/-- In the imported model every name here charges the unused fallback.
The final name is an ordinary extension and must keep that charge. -/
def recorded (key : String) (boxed : Bool) : Bool :=
  let e := program key boxed
  (derivedExposures e).map (·.map (·.owners)) == some [some [(key,some 0)],none] &&
    (neverPassingReads e).map (·.map (·.member)) == some ["V"]

#guard ["string","Algorithm","Invoke","Arguments","ext"].all fun key =>
  recorded key false && recorded key true

/- Outer Q depends on x. In the first two programs the dot route
fails before it could consult Q. In the last program the extension
is selectable. -/
private def failedEdge (mode : Nat) : Expr :=
  let one := alg [] [] [] [.num 1]
  let branchKey := if mode == 0 then "Q" else "Hidden"
  let branch := alg [] [] [privateProp branchKey one] [.num 0]
  let fam : Algorithm := .conditional none [] [⟨.litInt 1,branch⟩]
  let recv := if mode == 0 then Expr.resolve "Fam" else
    if mode == 1 then Expr.dotCall (.resolve "Fam") "Hidden" none else Expr.num 1
  let q := alg [] [] [] [.binary .add (.param "x") (.num 1)]
  let prop := alg [] [] [] [.binary .add (.dotCall recv "Q" none) (.num 0)]
  let owner := alg ["x"] [] [privateProp "Fam" fam,privateProp "Q" q,publicProp "P" prop] [.num 0]
  .algorithmExpr (alg [] [] [privateProp "G" owner] [.dotCall (.resolve "G") "P" none])

private def branchObservation (mode : Nat) (members : List String) : Bool :=
  let e := failedEdge mode
  (derivedExposures e).map (·.map (·.owners)) ==
    some [none,none,some [("x",some 0)],some [("x",some 0)],none] &&
    (neverPassingReads e).map (·.map (·.member)) == some members

-- Both rejected routes still charge Q in canonical Lean. The third
-- program genuinely needs the fallback and both systems refuse P.
#guard branchObservation 0 ["Q","P"]
#guard branchObservation 1 ["Hidden","P"]
#guard branchObservation 2 ["P"]

end Difference
end RustM4.Lookup
