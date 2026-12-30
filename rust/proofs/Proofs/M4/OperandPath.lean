import Proofs.M4.OperandSchedule

/-! Path normalization strips Grace from the stored root and each
fallback. Rebuilding the chain pairs two existing nodes on every
successful emission. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

variable {p q : Parser} {n i : raw.Node}

theorem open_error (p : Parser) (reason n) :
    Stays p.tree p.stack p.result (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' frame_step

private theorem to_root : ∀ (p : Parser) path n,
    Stays p.tree p.stack p.result (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Stays p.tree p.stack p.result (loop p path n))
  · frame_admissible
  intro loop ih p path n
  dsimp only
  repeat' first | apply ih | apply open_error | frame_step

theorem ungrace (run : opens.Parser.ungrace p n = .ok (i,q)) (ok : Valid p) :
    q.tree = p.tree ∧ Valid q ∧ Inside p.tree i := by
  rw [opens.Parser.ungrace] at run
  obtain ⟨e,get,run⟩ := returned run
  obtain ⟨inside,form⟩ := read get
  have good := form ok.tree
  cases h : e.form <;> rw [h] at run
  case Grace =>
    rw [h] at good
    obtain ⟨_,notice,run⟩ := returned run
    cases Result.ok_injective run
    rw [opens.Parser.open_error] at notice
    obtain ⟨t,_,notice⟩ := returned notice
    cases k : t.span <;> rw [k] at notice <;> obtain ⟨_,_,notice⟩ := returned notice <;>
      cases Result.ok_injective notice <;> exact ⟨rfl,ok,good⟩
  all_goals cases Result.ok_injective run; exact ⟨rfl,ok,inside⟩

private def Built (out : raw.Node × Parser) := Valid out.2 ∧ Inside out.2.tree out.1

private theorem from_root (path) : ∀ (p : Parser) n i,
    Returns (fun out => Valid p → Inside p.tree n → Built out)
      (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i,
      Returns (fun out => Valid p → Inside p.tree n → Built out) (loop p n i))
  · frame_admissible
  intro loop ih p n i out run ok current
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨ok,current⟩
  obtain ⟨j,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨⟨k,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,t⟩,emit,run⟩ := returned run
    obtain ⟨tree,after,fallback⟩ := ungrace strip ok
    rw [tree] at emit
    obtain ⟨step,node⟩ := emitted emit (fun _ => ⟨current,fallback⟩)
    rw [← tree] at step
    exact ih {v with tree := t} target j out run (after.move step) node
  all_goals simp at run

theorem normalize_open (run : opens.Parser.normalize_open p n = .ok (i,q))
    (ok : Valid p) : Valid q ∧ Inside q.tree i := by
  rw [opens.Parser.normalize_open] at run
  obtain ⟨⟨r,t,v,d,s,o,path,root⟩,down,run⟩ := returned run
  obtain ⟨⟨mid,u⟩,strip,rest⟩ := returned run
  have prior : State t s o := to_root p _ _ _ down ok
  obtain ⟨tree,after,inside⟩ := ungrace strip prior
  rw [← tree] at inside
  exact from_root path u mid _ (i,q) rest after inside

end RustM4.ParserRoom.Operands.Pass
