import Proofs.M4.SourceFrontierDrop
import Proofs.M4.JournalOpen

/-! Publishing one expression consumes its list of live operands.
The parser can remove a spread instead, leaving the operand behind.
In each case other roots can keep their handles. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs parser Access.Root

variable {a t : raw.Tree} {xs : List Job} {n i : raw.Node} {p q : Parser}

private theorem same (a : raw.Tree) (v : alloc.vec.Vec raw.Expr) (f : raw.Form) :
    uses {a with nodes := v} f = uses a f := by cases f <;> rfl

theorem Frontier.push {e : raw.Expr}
    (prior : Frontier a (uses a e.form ++ xs))
    (call : raw.Tree.push_expr a e = .ok (n,t)) : Frontier t (.row n :: xs) := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have added := Host.pushedAny push
  have get : v.val[a.nodes.val.length]? = some e := by simp [added]
  refine expression (a := a) ?_ (by simp) get ?_
  · rwa [same]
  intro r old
  cases old with
  | scope read => exact .scope read
  | @row k y read =>
    rw [←same a v y.form]
    apply Original.row
    change v.val[k.val]? = some y
    rwa [added,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]

theorem Frontier.spread {e : raw.Expr} {marker}
    (prior : Frontier a (.row n :: xs)) (read : a.nodes.val[n.val]? = some e)
    (form : e.form = .Spread i marker) : Frontier a (.row i :: xs) := by
  have below := prior.release (.row read)
  rw [form] at below
  exact below

private theorem peel (p : Parser) : ∀ n,
    Returns (fun k => Frontier p.tree (.row n :: xs) → Frontier p.tree (.row k :: xs))
      (expression.Parser.strip_spreads p n) := by
  unfold expression.Parser.strip_spreads
  apply expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ n,
      Returns (fun k => Frontier p.tree (.row n :: xs) → Frontier p.tree (.row k :: xs)) (loop n))
  · frame_admissible
  intro loop ih n k run prior
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread => exact ih _ _ run (prior.spread (ParserRoom.Blocks.read_node get) form)
  all_goals cases Result.ok_injective run; exact prior

theorem Frontier.operand {issue}
    (prior : Frontier p.tree (.row n :: xs))
    (run : expression.Parser.operand p n issue = .ok (i,q)) :
    q.tree = p.tree ∧ q.result = p.result ∧ Frontier p.tree (.row i :: xs) := by
  rw [expression.Parser.operand] at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread =>
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,strip,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,peel {p with input := r} _ _ strip
      (prior.spread (ParserRoom.Blocks.read_node get) form)⟩
  all_goals cases Result.ok_injective run; exact ⟨rfl,rfl,prior⟩

end RustM4.SourceAdmission.SourceBranches.Expansion
