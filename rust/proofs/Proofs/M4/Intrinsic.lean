import Relations.M4.Intrinsic
import Relations.M4.NativeContents
import Proofs.M4.Letters
import Proofs.M4.DotRoutes
import Proofs.M4.Consumers

/-! The declaration wins over any intrinsic, including Algorithm. Both
certain and possible misses select the same name rule. Check the
canonical charge at this edge and the resulting owners on small trees. -/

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

open KatLang KatLang.NavigationSourceDomain

/-- At a structural miss, the extracted decision to consult the stored
fallback selects exactly the canonical requirement list. Both forms of
miss have the same behavior. The prelude and the edge need only their
spelling facts, with equal words represented by equal name handles. -/
theorem canonical_miss {g : graph.Graph} {ops : Slice prelude.Operation}
    {f : Facts} {n : graph.Name} {key : String} (names : Words.Identifies g.names)
    (pre : SourceImage.Catalogue g f.prelude ops) (spells : Heads.readsText g n key)
    (gap : Miss) {outer inner : KatLang.NavigationSourceDomain.Stack}
    {edge : Expr} {checked : List Located}
    (miss : dottedRequirements outer inner edge = .miss checked ∨
      dottedRequirements outer inner edge = .runtime checked) (receiver extra : Reqs) :
    ∃ r b, queries.Facts.miss_route f n gap = .ok r ∧
      exposure.collect.reads_fallback r = .ok b ∧
      (b = true ↔ DotMiss.ofName key = .extension) ∧
      dotRequirements outer inner edge key receiver extra =
        if b then Reqs.cat receiver extra else receiver := by
  obtain ⟨r,route,_,read⟩ := permitted f n gap
  have named {i : graph.Name} {s : String} (h : Words.Spells g.names i
      (.text (RustM2.Encoding.units s))) : n = i ↔ key = s := by
    refine (names _ _ _ _ spells h).trans ⟨fun eq =>
      RustM2.Encoding.units_injective (Words.Word.text.inj eq), ?_⟩
    rintro rfl
    rfl
  obtain ⟨str,algorithm,invoke,args,_⟩ := pre
  have same : ordinary f.prelude n = true ↔ DotMiss.ofName key = .extension := by
    simp only [ordinary,Bool.and_eq_true,bne_iff_ne,ne_eq,named str,named invoke,
      named args,named algorithm,DotMiss.ofName]
    split_ifs <;> simp_all
  refine ⟨r,_,route,read,same,?_⟩
  rcases miss with h|h <;> simp only [dotRequirements,h,same]

namespace Difference

/-- The two rows of F(k) declare public V = 1.k and return 0. The root reads F.V. The parser
stores the fallback even when dispatch can never use it. -/
def program (key : String) (boxed : Bool) : Expr :=
  let dot : Expr := .dotMember (.num 1) key (.param key) none
  let v := alg [] [] [] [if boxed then .listLiteral [dot] else dot]
  let f := alg [key] [] [publicProp "V" v] [.num 0]
  .algorithmExpr (alg [] [] [privateProp "F" f] [.dotCall (.resolve "F") "V" none])

/-- The extension captures its enclosing binding. Each intrinsic keeps
the same written fallback but charges no owner. -/
def recorded (key : String) (boxed : Bool) : Bool :=
  let e := program key boxed
  let owners := if key == "ext" then some [(key,some 0)] else none
  let denied := if key == "ext" then ["V"] else []
  (derivedExposures e).map (·.map (·.owners)) == some [owners,none] &&
    (neverPassingReads e).map (·.map (·.member)) == some denied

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
  let captured := some [("x",some 0)]
  (derivedExposures e).map (·.map (·.owners)) ==
    some [none,none,captured,if mode == 2 then captured else none,none] &&
    (neverPassingReads e).map (·.map (·.member)) == some members

-- A failed path stops at the offending edge. Only the extension
-- reaches Q and prevents reading P.
#guard branchObservation 0 ["Q"]
#guard branchObservation 1 ["Hidden"]
#guard branchObservation 2 ["P"]

end Difference
end RustM4.Lookup
