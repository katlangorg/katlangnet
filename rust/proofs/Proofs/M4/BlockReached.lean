import Proofs.M4.BlockExpressions
import Proofs.M4.BlockDispatch
import Proofs.M4.BlockNested
import Proofs.M4.BlockCount

/-! Address conservation on actual parser runs. A terminal stop can
leave arbitrarily many frames and unpublished rows. The disjointness
of the published addresses follows without draining those frames. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {p q : Parser} {a : raw.Tree} {s : Stack} {x : Action} {xs : List Action}
  {ready : Bool} {w : Driver.SourceFile}

theorem Available.drop {n} (val : Available a (x :: xs) n) : Available a xs n := by
  apply val.move (fun _ _ h => h)
  intro j f
  refine ⟨f.1,fun mem => f.2 ?_⟩
  rw [pool_cons]
  exact List.mem_append_right _ mem

theorem Typed.start (t : Typed (x :: xs) ready) (notExit : x ≠ .Exit) :
    (consumes x = true → ready = true) ∧ Typed xs (produces x) := by
  cases x <;> first | exact t | contradiction

theorem dispatch {text}
    (prior : Active p) (live : p.input.stopped = false)
    (pop : Stack.pop p.stack = .ok (some x,s))
    (step : Machine.dispatch text {p with stack := s} x = .ok q) : Active q := by
  obtain ⟨xs,flag,stack,ok,running⟩ := prior
  obtain ⟨typed,value⟩ := running live
  cases xs with
  | nil => rw [Machine.done stack] at pop;cases Result.ok_injective pop
  | cons y ys =>
    obtain ⟨after,get,next⟩ := Machine.pop stack
    have pair := Result.ok_injective (get.symm.trans pop)
    have act : y = x := Option.some.inj (congrArg Prod.fst pair)
    have stackEq : after = s := congrArg Prod.snd pair
    subst y after
    by_cases closed : x = .Exit
    · subst x
      cases Result.ok_injective step
      rw [Typed] at typed
      exact ⟨ys,flag,next,ok.tail,fun _ => ⟨typed,fun h n eq => (value h n eq).drop⟩⟩
    obtain ⟨can,done⟩ := typed.start closed
    have beginAt : Start {p with stack := s} x := ⟨ys,next,ok,done,fun h => value (can h)⟩
    cases x with
    | Body => exact Pass.bodies beginAt step
    | Expr => exact Expr.expressions beginAt step
    | Pattern =>
      exact Tail.active (Pass.patterns {p with stack := s} text _ q step beginAt.tail)
    | Exit => contradiction

theorem initial (w : Driver.SourceFile) : Active w.initial := by
  refine ⟨_,false,w.start.frames,?_,?_⟩
  · rw [w.start.allocated]
    constructor <;> simp [pool,waiting,future,reserved,claimed,properties,props,Registry.allArms,
      slots,Machine.start,Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
      Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  intro _
  simp [Typed,consumes,Machine.start]

theorem reached (path : Reached w p) : Active p := by
  induction path with
  | start => exact initial _
  | next _ live pop step ih => exact dispatch ih live pop step

theorem owned {t cap profile d} (read : parser.parse t cap profile = .ok d) :
    (claimed d.tree).Nodup := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,rfl,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [←tree]
    obtain ⟨_,_,_,ok,_⟩ := reached seen
    exact (List.nodup_append.mp ok.unique).2.1
  obtain ⟨_,_,get,lex,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  simp [claimed,Registry.allArms,properties]

end RustM4.ParserRoom.Blocks
