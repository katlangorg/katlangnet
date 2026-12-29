import Proofs.M4.UseOpenRead
import Proofs.M4.UseEmit

/-! Rebuilding an open path never invents a second block use.
The current target and fallback are both ordinary after each dot. -/

namespace RustM4.ParserRoom.Uses.Open

open Aeneas.Std katlang_kernel RustM3 parser declarations Access.Root
variable {p q : Parser} {n i : raw.Node} {xs : List Action}

private def Built (xs : List Action) (p : Parser) (out : raw.Node × Parser) :=
  Progress ⟨p.tree,xs,[]⟩ ⟨out.2.tree,xs,[]⟩ ∧ out.2.stack = p.stack ∧
    Space.node ⟨out.2.tree,xs,[]⟩ out.1

private theorem from_root (xs : List Action) (path) : ∀ (p : Parser) n i,
    Returns (fun out => Safe ⟨p.tree,xs,[]⟩ → Space.node ⟨p.tree,xs,[]⟩ n →
      Built xs p out) (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Returns (fun out => Safe ⟨p.tree,xs,[]⟩ →
      Space.node ⟨p.tree,xs,[]⟩ n → Built xs p out) (loop p n i))
  · frame_admissible
  intro loop ih p n i out run ok current
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨ok.same,rfl,current⟩
  obtain ⟨j,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    have child := ok.toIntact.read get
    rw [form] at child
    obtain ⟨⟨k,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,t⟩,emit,run⟩ := returned run
    obtain ⟨tree,stack,fallback⟩ := ungrace strip ok child.2.2
    rw [tree] at emit
    obtain ⟨step,node⟩ := ok.ordinary emit ⟨current,trivial,fallback⟩ (by simp [Blocks.block])
    obtain ⟨later,same,valid⟩ := ih {v with tree := t} target j out run step.safe node
    exact ⟨step.trans later,same.trans stack,valid⟩
  all_goals simp at run

theorem normalize_open (run : opens.Parser.normalize_open p n = .ok (i,q))
    (ok : Safe ⟨p.tree,xs,[]⟩) (use : Space.node ⟨p.tree,xs,[]⟩ n) :
    Progress ⟨p.tree,xs,[]⟩ ⟨q.tree,xs,[]⟩ ∧ q.stack = p.stack ∧
      Space.node ⟨q.tree,xs,[]⟩ i := by
  rw [opens.Parser.normalize_open] at run
  obtain ⟨⟨r,t,v,d,s,o,path,root⟩,down,run⟩ := returned run
  obtain ⟨⟨mid,u⟩,strip,rest⟩ := returned run
  obtain ⟨tree,stack,here⟩ := to_root xs p _ n _ down ok use
  change t = p.tree at tree
  change s = p.stack at stack
  subst t s
  obtain ⟨first,prior,target⟩ := ungrace strip ok here
  have move := from_root xs path u mid _ (i,q) rest
  change u.tree = p.tree at first
  have clean : Safe ⟨u.tree,xs,[]⟩ := by rw [first];exact ok
  have node : Space.node ⟨u.tree,xs,[]⟩ mid := by rw [first];exact target
  obtain ⟨good,last,result⟩ := move clean node
  rw [first] at good
  exact ⟨good,last.trans prior,result⟩

end RustM4.ParserRoom.Uses.Open
