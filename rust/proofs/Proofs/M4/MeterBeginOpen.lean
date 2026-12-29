import Proofs.M4.MeterBriskNames
import Proofs.M4.JournalGroups

/-! Starting an open installs a fresh vector with no deferred
normalization charge. Both diagnostics preceding the keyword
preserve the cursor needed to prove progress. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem new_list {list : opens.OpenList} (make : raw.Tree.bundle a = .ok (list.items,p.tree))
    (run : Parser.body p (.Target list) = .ok q) :
    Flow a p.stack q.tree q.stack 289 := by
  rw [Parser.body] at run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  intro xs stack
  refine ⟨_,Targets.pushed stack push,?_⟩
  refine pay (xs := xs) (ys := .Body (.Target list) :: xs) (pending make) ?_
  simp only [List.map_cons,List.sum_cons,fee]
  omega

theorem begin_open (p : Parser) (scope : ScopeState) :
    Work p.tree p.stack 289 (opens.Parser.begin_open p scope) := by
  intro q get
  rw [opens.Parser.begin_open.eq_def] at get
  obtain ⟨m,dupe,get⟩ := returned get
  have move : Flow p.tree p.stack m.tree m.stack 0 := by
    split at dupe
    · obtain ⟨_,_,dupe⟩ := returned dupe
      cases Result.ok_injective dupe; exact Flow.refl _ _
    cases Result.ok_injective dupe; exact Flow.refl _ _
  obtain ⟨b,_,get⟩ := returned get
  obtain ⟨u,late,get⟩ := returned get
  have keep : Flow m.tree m.stack u.tree u.stack 0 := by
    cases b
    · cases Result.ok_injective late;exact Flow.refl _ _
    obtain ⟨_,_,late⟩ := returned late
    cases Result.ok_injective late;exact Flow.refl _ _
  obtain ⟨z,push,get⟩ := returned get
  have cost : Flow p.tree p.stack z.tree z.stack 0 := (move.trans keep).trans (plan push rfl)
  obtain ⟨⟨token,v⟩,_,get⟩ := returned get
  obtain ⟨same,_,get⟩ := returned get
  cases same
  case' true =>
    obtain ⟨starts,_,get⟩ := returned get
    cases starts
    case true =>
      obtain ⟨⟨rows,t⟩,make,get⟩ := returned get
      have openCost := new_list (p := {z with input := v,tree := t}) (q := q)
        (list := ⟨{scope with «open» := true},token.span,rows⟩) make get
      exact cost.trans openCost
  all_goals
    obtain ⟨⟨_,_⟩,_,get⟩ := returned get
    obtain ⟨_,_,get⟩ := returned get
    obtain ⟨flag,_,get⟩ := returned get
    cases flag
    · cases Result.ok_injective get;exact cost.raise (by decide)
    obtain ⟨_,_,get⟩ := returned get
    cases Result.ok_injective get;exact cost.raise (by decide)

open Journal

theorem begin_progress {scope t} (ok : Journal.OnTape w (stamp p.input))
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (step : opens.Parser.begin_open p scope = .ok q) :
    clock p.input < clock q.input := by
  rw [opens.Parser.begin_open.eq_def] at step
  obtain ⟨m,dupe,step⟩ := returned step
  have move : Tracked (stamp p.input) (stamp m.input) := by
    split at dupe
    · obtain ⟨_,err,dupe⟩ := returned dupe
      cases Result.ok_injective dupe
      exact Journal.here _ _ _ err
    cases Result.ok_injective dupe
    exact .refl _
  obtain ⟨b,_,step⟩ := returned step
  obtain ⟨u,late,step⟩ := returned step
  have keep : Tracked (stamp m.input) (stamp u.input) := by
    cases b
    · cases Result.ok_injective late;exact .refl _
    obtain ⟨_,err,late⟩ := returned late
    cases Result.ok_injective late
    exact Journal.here _ _ _ err
  obtain ⟨z,push,step⟩ := returned step
  obtain ⟨⟨_,v⟩,take,step⟩ := returned step
  have tr : Tracked (stamp p.input) (stamp z.input) :=
    (move.trans keep).trans (Journal.plan _ _ _ push)
  have lt := past ok read live tr take
  apply lt.trans_le
  refine keep_run ?_ step
  repeat' first | apply Journal.plan | parse_step

end RustM4.ParserRoom.Meter
