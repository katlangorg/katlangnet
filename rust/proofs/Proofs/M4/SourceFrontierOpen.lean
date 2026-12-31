import Proofs.M4.SourceFrontierOperand
import Proofs.M4.SourceOpenBodies

/-! A recovered open can discard a dot argument. Release the written
dots and their discarded arguments on the way down. On the way back
each new dot takes the previous target as its sole child. The stored
fallback remains available to lookup without adding a discovery job. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel parser.declarations SourceImage.Discovery Access.Root

variable {xs : List Job} {p q : parser.Parser} {i n : raw.Node}

private theorem report {reason} (call : opens.Parser.open_error p reason i = .ok q) :
    q.tree = p.tree := by
  rw [opens.Parser.open_error.eq_def] at call
  obtain ⟨e,_,call⟩ := returned call
  cases loc : e.span <;> rw [loc] at call <;>
    obtain ⟨_,_,call⟩ := returned call <;> cases Result.ok_injective call <;> rfl

private theorem strip (call : opens.Parser.ungrace p n = .ok (i,q)) :
    q.tree = p.tree ∧ (Frontier p.tree (.row n :: xs) → Frontier p.tree (.row i :: xs)) := by
  rw [opens.Parser.ungrace.eq_def] at call
  obtain ⟨e,get,call⟩ := returned call
  cases form : e.form <;> rw [form] at call
  case Grace =>
    obtain ⟨_,note,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨report note,fun prior => ?_⟩
    have below := prior.release (.row (ParserRoom.Blocks.read_node get))
    rw [form] at below
    exact below
  all_goals cases Result.ok_injective call; exact ⟨rfl,id⟩

/-- Normalization can only append dots with no argument lists. -/
private def Rebuilt (a t : raw.Tree) :=
  ∀ e ∈ t.nodes.val, e ∈ a.nodes.val ∨ ∃ r x fb, e.form = .Dot r x none fb

private theorem unchanged (a : raw.Tree) : Rebuilt a a := fun _ h => .inl h

private def Follow (a t : raw.Tree) (i j : raw.Node) (xs : List Job) :=
  t = {a with nodes := t.nodes} ∧ Rebuilt a t ∧ (Frontier a (.row i :: xs) → Frontier t (.row j :: xs))

private theorem descend (xs : List Job) : ∀ (p : parser.Parser) path n,
    Returns (fun out => Follow p.tree out.2.1 n out.2.2.2.2.2.2.2 xs)
      (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : parser.Parser) path n,
      Returns (fun out => Follow p.tree out.2.1 n out.2.2.2.2.2.2.2 xs) (loop p path n))
  · frame_admissible
  intro loop ih p path n out run
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot receiver x args fallback =>
    obtain ⟨v,prepare,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have same : v.tree = p.tree := by
      cases args
      · cases Result.ok_injective prepare
        rfl
      exact report prepare
    have tail := ih v _ receiver out run
    rw [same] at tail
    exact ⟨tail.1,tail.2.1,fun prior => tail.2.2 (prior.receiver (ParserRoom.Blocks.read_node get) form)⟩
  all_goals cases Result.ok_injective run; exact ⟨rfl,unchanged _,id⟩

private theorem ascend (xs : List Job) (path) : ∀ (p : parser.Parser) n k,
    Returns (fun out => Follow p.tree out.2.tree n out.1 xs)
      (opens.Parser.normalize_open_loop1 p path n k) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : parser.Parser) n k,
      Returns (fun out => Follow p.tree out.2.tree n out.1 xs) (loop p n k))
  · frame_admissible
  intro loop ih p n k out run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨rfl,unchanged _,id⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨⟨_,v⟩,unmark,run⟩ := returned run
    obtain ⟨⟨target,t⟩,emit,run⟩ := returned run
    have tail : Follow t out.2.tree target out.1 xs := ih _ target _ out run
    rw [raw.Tree.emit,(strip (xs := xs) unmark).1] at emit
    refine ⟨?_,?_,fun prior => tail.2.2 (Frontier.push prior emit)⟩
    all_goals
      rw [raw.Tree.push_expr] at emit
      obtain ⟨_,add,emit⟩ := returned emit
      cases Result.ok_injective emit
    · rw [tail.1]
    intro z h
    rcases tail.2.1 z h with member | dot
    · rw [Host.pushedAny add] at member
      rcases List.mem_append.mp member with old | new
      · exact .inl old
      cases List.mem_singleton.mp new
      exact .inr ⟨_,_,_,rfl⟩
    exact .inr dot
  all_goals simp at run

theorem Frontier.rebuilt (prior : Frontier p.tree (.row n :: xs))
    (call : opens.Parser.normalize_open p n = .ok (i,q)) :
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ Frontier q.tree (.row i :: xs) ∧
      ∀ e ∈ q.tree.nodes.val, e ∈ p.tree.nodes.val ∨ ∃ r x fb, e.form = .Dot r x none fb := by
  rw [opens.Parser.normalize_open.eq_def] at call
  obtain ⟨⟨_,t,_,_,_,_,_,_⟩,down,call⟩ := returned call
  obtain ⟨⟨_,u⟩,unmark,up⟩ := returned call
  obtain ⟨frame,before,go⟩ := descend xs p _ n _ down
  obtain ⟨same,move⟩ := strip (xs := xs) unmark
  have finish : Follow u.tree q.tree _ i xs := ascend xs _ u _ _ _ up
  change u.tree = t at same
  rw [same] at finish
  exact ⟨by rw [finish.1]; rw [show t = {p.tree with nodes := t.nodes} from frame],
    finish.2.2 (move (go prior)),fun e h => (finish.2.1 e h).elim (before e) Or.inr⟩

theorem Frontier.normalize (prior : Frontier p.tree (.row n :: xs))
    (call : opens.Parser.normalize_open p n = .ok (i,q)) :
    q.tree = {p.tree with nodes := q.tree.nodes} ∧ Frontier q.tree (.row i :: xs) := by
  have result := prior.rebuilt call
  exact ⟨result.1,result.2.1⟩

end RustM4.SourceAdmission.SourceBranches.Expansion
