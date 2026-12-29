import Proofs.M4.UseFlow

/-! Following a chain of open targets only reads stored children.
Removing a Grace marker exposes its already ordinary operand. -/

namespace RustM4.ParserRoom.Uses.Open

open Aeneas.Std katlang_kernel RustM3 parser declarations Access.Root
variable {p q : Parser} {n i : raw.Node} {xs : List Action}

theorem notice {reason} (run : opens.Parser.open_error p reason n = .ok q) :
    q.tree = p.tree ∧ q.stack = p.stack := by
  rw [opens.Parser.open_error] at run
  obtain ⟨e,_,run⟩ := returned run
  cases h : e.span <;> rw [h] at run <;> obtain ⟨_,_,run⟩ := returned run <;>
    cases Result.ok_injective run <;> exact ⟨rfl,rfl⟩

theorem ungrace (run : opens.Parser.ungrace p n = .ok (i,q))
    (ok : Safe ⟨p.tree,xs,[]⟩) (use : Space.node ⟨p.tree,xs,[]⟩ n) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ Space.node ⟨p.tree,xs,[]⟩ i := by
  rw [opens.Parser.ungrace] at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Grace =>
    obtain ⟨_,error,run⟩ := returned run
    cases Result.ok_injective run
    have read := ok.toIntact.read get
    rw [h] at read
    exact ⟨(notice error).1,(notice error).2,read⟩
  all_goals cases Result.ok_injective run;exact ⟨rfl,rfl,use⟩

private abbrev Parts := reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
  Declarations × parser.Stack × Option raw.Node × alloc.vec.Vec raw.Node × raw.Node

private abbrev Walk (xs : List Action) (p : Parser) (n : raw.Node) (m : Result Parts) :=
  Returns (fun out => Safe ⟨p.tree,xs,[]⟩ → Space.node ⟨p.tree,xs,[]⟩ n →
    out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack ∧
      Space.node ⟨p.tree,xs,[]⟩ out.2.2.2.2.2.2.2) m

theorem to_root (xs : List Action) : ∀ (p : Parser) path n,
    Walk xs p n (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Walk xs p n (loop p path n))
  · frame_admissible
  intro loop ih p path n out run ok use
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Dot =>
    obtain ⟨v,prepare,run⟩ := returned run
    obtain ⟨l,_,run⟩ := returned run
    have same : v.tree = p.tree ∧ v.stack = p.stack := by
      split at prepare
      · exact notice prepare
      cases Result.ok_injective prepare
      exact ⟨rfl,rfl⟩
    have read := ok.toIntact.read get
    rw [h] at read
    have next := ih v l _ out run
    rw [same.1,same.2] at next
    exact next ok read.1
  all_goals cases Result.ok_injective run;exact ⟨rfl,rfl,use⟩

end RustM4.ParserRoom.Uses.Open
