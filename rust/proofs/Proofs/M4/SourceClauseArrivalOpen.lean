import Proofs.M4.SourceClauseArrivalTargets

/-! A new open list follows an actual advance. Keep the starter
test for the target while paying for its newly allocated scratch list. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem opening {scope owner token} {m : Parser} (h : Start w p q)
    (read : reader.Reader.current p.input = .ok token) (live : token.kind ≠ .EndOfFile)
    (prior : Flow p.tree p.stack m.tree m.stack 0)
    (track : Tracked (stamp p.input) (stamp m.input))
    (run : opens.Parser.begin_open m scope = .ok q) :
    Issued p (.Body (.Scope owner)) q := by
  have progress : clock p.input < clock q.input := by
    by_cases earlier : clock p.input < clock m.input
    · exact earlier.trans_le (monotone (Journal.begin_open _ _ _ run))
    have eq := Nat.le_antisymm (Nat.le_of_not_gt earlier) (monotone track)
    exact (monotone track).trans_lt
      (Meter.begin_progress (track.bound h.prior) (still track eq read) live run)
  rintro xs stack units ⟨valid,ready,k,owed,bound⟩
  rw [cons _ _ _ rfl,owed.zero h.live id] at bound
  simp only [fee] at bound
  generalize eq : m = head at run
  have cost : Flow p.tree p.stack head.tree head.stack 0 := by rw [←eq]; exact prior
  clear eq prior track m
  rw [opens.Parser.begin_open.eq_def] at run
  obtain ⟨m,dupe,run⟩ := returned run
  have move : Flow head.tree head.stack m.tree m.stack 0 := by
    split at dupe
    · obtain ⟨_,_,dupe⟩ := returned dupe
      cases Result.ok_injective dupe; exact Flow.refl _ _
    cases Result.ok_injective dupe; exact Flow.refl _ _
  obtain ⟨b,_,run⟩ := returned run
  obtain ⟨u,late,run⟩ := returned run
  have keep : Flow m.tree m.stack u.tree u.stack 0 := by
    cases b
    · cases Result.ok_injective late;exact Flow.refl _ _
    obtain ⟨_,_,late⟩ := returned late
    cases Result.ok_injective late;exact Flow.refl _ _
  obtain ⟨z,push,run⟩ := returned run
  have endCost : Flow p.tree p.stack z.tree z.stack 0 := (cost.trans (move.trans keep)).trans (plan push rfl)

  obtain ⟨ys,after,work⟩ := endCost xs stack
  obtain ⟨post,safe,le⟩ := work valid ready.rest
  obtain ⟨⟨t,v⟩,_,run⟩ := returned run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' true =>
    obtain ⟨starts,test,run⟩ := returned run
    cases starts
    case true =>
      obtain ⟨⟨rows,a⟩,make,run⟩ := returned run
      change Parser.body {z with input := v, tree := a}
        (.Target ⟨{scope with «open» := true},t.span,rows⟩) = .ok q at run
      rw [Parser.body] at run
      obtain ⟨_,push,run⟩ := returned run
      have later := progress
      cases Result.ok_injective run
      obtain ⟨good,charge⟩ := Meter.pending make post
      refine ⟨_,Targets.pushed after push,good,.inr ⟨_,ys,rfl,safe,started test⟩,0,.clear,?_⟩
      change total a (.Body (.Target ⟨{scope with «open» := true},t.span,rows⟩) :: ys) + 2 * units ≤
        190 * clock v + 8 + 0
      change clock p.input < clock v at later
      simp only [total,keys,List.flatMap_cons,key,List.singleton_append,List.map_cons,List.sum_cons,fee]
      unfold total at bound le
      unfold keys at bound le charge
      omega
  all_goals
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨flag,_,run⟩ := returned run
    cases flag
    · cases Result.ok_injective run; exact ⟨ys,after,post,.inl safe,0,.clear,by simp only [added] at *; omega⟩
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ys,after,post,.inl safe,0,.clear,by simp only [added] at *; omega⟩

end RustM4.Configured.SourceClauseArrival.Gauge
