import Proofs.M4.JournalTrace
import Proofs.M4.UseTail
import Proofs.M4.UseFree

/-! Reduction from separate ordinary uses to per-action preservation.
Match the heap stack to its unique pending prefix before taking the
register fact from the independent address accounting proof. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (consumes produces future reserved direct Typed Register Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

open Journal (Clean stamp)

def Actions : Prop :=
  ∀ {p q : Parser} {text x}, Start p x → x ≠ .Exit →
    Machine.dispatch text p x = .ok q → Clean (stamp q.input) → Active q

theorem initial (w : Driver.SourceFile) : Active w.initial := by
  obtain ⟨xs,_,stack,sound,_⟩ := Blocks.initial w
  have eq := one_stack stack w.start.frames
  subst xs
  apply Or.inl
  refine ⟨_,w.start.frames,⟨?_,sound⟩,?_⟩
  · rw [w.start.allocated]
    constructor <;> simp [Space.body,Space.bundle,Space.frame,Blocks.slots,Blocks.reserved,
      Blocks.claimed,Blocks.properties,Blocks.props,Registry.allArms,Machine.start,Machine.root,
      Machine.setup,Machine.rootTree,Machine.output,Machine.blank,Arena.addBody,Arena.vacant,
      Arena.list,alloc.vec.Vec.new,Arena.fresh]
  simp [Typed,consumes,Machine.start]

theorem Active.stack (ok : Active p) :
    ∃ ys ready, Machine.Pending p.stack ys ∧ Typed ys ready ∧
      Safe ⟨p.tree,ys,if ready then held p.tree p.result else []⟩ := by
  rcases ok with ⟨zs,stack,h,t⟩ | ⟨zs,stack,h,t⟩
  · exact ⟨zs,false,stack,t,h⟩
  exact ⟨zs,true,stack,t,h⟩

theorem dispatch {w : Driver.SourceFile} (actions : Actions)
    (prior : Reached w p) (live : Clean (stamp p.input)) (ok : Active p)
    (pop : parser.Stack.pop p.stack = .ok (some x,s))
    (step : Machine.dispatch w.text {p with stack := s} x = .ok q)
    (clean : Clean (stamp q.input)) : Active q := by
  obtain ⟨xs,flag,stack,t,safe⟩ := ok.stack
  obtain ⟨more,_,other,_,running⟩ := Blocks.reached prior
  have align := one_stack other stack
  subst more
  obtain ⟨typed,value⟩ := running live.2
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
      rw [Typed] at t
      cases flag
      · exact .inl ⟨ys,next,safe.pop.safe,t⟩
      have move := safe.transfer (v := held p.tree p.result) (fun _ m => List.mem_append_right _ m)
      exact .inr ⟨ys,next,move.safe,t⟩
    obtain ⟨needed,done⟩ := t.start closed
    have start : Start {p with stack := s} x := by
      refine ⟨ys,next,done,?_,fun h => value ((typed.start closed).1 h)⟩
      cases need : consumes x
      · exact safe.drop.safe
      rw [needed need] at safe
      exact safe
    exact actions start closed step clean

theorem clean_uses (actions : Actions) {t : Units} {cap profile d}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) (r) : CoreView.SeparateUses r d.tree d.root := by
  obtain ⟨root,w,q,_,_,_,path,ok,_,tree⟩ := Journal.clean_parse le read clean
  have state := Journal.each (P := Active) (fun _ => initial _) (dispatch actions) path ok
  obtain ⟨_,_,_,_,safe⟩ := state.stack
  rw [tree] at safe
  rw [root]
  exact safe.toIntact.separate (published read) r

end RustM4.ParserRoom.Uses
