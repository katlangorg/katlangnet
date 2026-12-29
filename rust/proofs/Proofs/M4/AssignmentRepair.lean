import Proofs.M4.AssignmentFlow

/-! Any property of the tree preserved by a successful rebinding
survives both passes over a written signature. These include the
repairs for repeated collectors and for invalid meta parameters. -/

namespace RustM4.ParserRoom.Targets.Repair

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.signatures

def Stable (P : raw.Tree → Prop) := ∀ {a b i j x}, P a → raw.Tree.rebind a i j x = .ok b → P b

variable {P : raw.Tree → Prop} (stable : Stable P)

include stable

private theorem remove_meta (id) : ∀ a i,
    Returns (fun b => P a → P b) (remove_level_meta_loop a id i) := by
  apply remove_level_meta_loop.fixpoint_induct id
    (motive := fun loop => ∀ a i, Returns (fun b => P a → P b) (loop a i))
  · frame_admissible
  intro loop ih a i out run old
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact old
  obtain ⟨x,_,run⟩ := returned run
  obtain ⟨mid,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  apply ih mid j out run
  cases x
  case' Bind =>
    obtain ⟨metaBinder,_,adjust⟩ := returned adjust
    cases metaBinder
    case true => exact stable old adjust
  all_goals cases Result.ok_injective adjust;exact old

private theorem scan (text numbers id count) : ∀ h a i collector,
    Returns (fun out => P a → P out.2)
      (parser.signatures.Head.level_loop h text numbers a id count i collector) := by
  apply parser.signatures.Head.level_loop.fixpoint_induct text numbers id count
    (motive := fun loop => ∀ h a i collector,
      Returns (fun out => P a → P out.2) (loop h a i collector))
  · frame_admissible
  intro loop ih h a i collector out run old
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact old
  obtain ⟨x,_,run⟩ := returned run
  obtain ⟨⟨_,mid,c⟩,adjust,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨next,_,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  apply ih next mid j c out run
  cases x
  case' Bind =>
    obtain ⟨collects,_,adjust⟩ := returned adjust
    cases collects
    case true =>
      obtain ⟨⟨_,_⟩,write,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      cases collector
      · cases Result.ok_injective write;exact old
      obtain ⟨_,edit,write⟩ := returned write
      cases Result.ok_injective write
      exact stable old edit
  all_goals cases Result.ok_injective adjust;exact old

private def repaired (a : raw.Tree)
    (out : Entries.Fields (alloc.vec.Vec raw.Clauses × parser.signatures.Head)) : Prop :=
  P a → P ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1⟩

private def ordinary (a : raw.Tree) (out : Entries.Fields (alloc.vec.Vec raw.Clauses)) : Prop :=
  P a → P ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2⟩

private theorem levels (numbers text) : ∀ a h i,
    Returns (repaired (P := P) a) (Parser.signature_loop0 a numbers text h i) := by
  apply Parser.signature_loop0.fixpoint_induct numbers text
    (motive := fun loop => ∀ a h i, Returns (repaired (P := P) a) (loop a h i))
  · frame_admissible
  intro loop ih a h i out run old
  dsimp only at run
  split at run
  · obtain ⟨⟨next,mid⟩,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    rw [parser.signatures.Head.level] at step
    obtain ⟨count,_,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    exact ih mid next j out run (scan stable text _ i count _ _ _ _ (next,mid) step old)
  cases Result.ok_injective run;exact old

private theorem clear_meta : ∀ a i,
    Returns (ordinary (P := P) a) (Parser.signature_loop1 a i) := by
  apply Parser.signature_loop1.fixpoint_induct
    (motive := fun loop => ∀ a i, Returns (ordinary (P := P) a) (loop a i))
  · frame_admissible
  intro loop ih a i out run old
  dsimp only at run
  split at run
  · obtain ⟨mid,repair,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    rw [remove_level_meta] at repair
    exact ih mid j out run (remove_meta stable i a _ mid repair old)
  cases Result.ok_injective run;exact old

theorem signature {p q : parser.Parser} {text root pos facts} (old : P p.tree)
    (run : Parser.signature p text root pos = .ok (facts,q)) : P q.tree ∧ q.stack = p.stack := by
  rw [Parser.signature] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨n,b,l,s,v,c,_⟩,walk,run⟩ := returned run
  have after : P ⟨n,b,l,s,v,c⟩ := levels stable p.numbers text _ _ _ _ walk old
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_,_,_,_,_⟩,repair,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨clear_meta stable _ _ _ repair after,rfl⟩
    cases Result.ok_injective run
    exact ⟨after,rfl⟩
  cases Result.ok_injective run
  exact ⟨after,rfl⟩

end RustM4.ParserRoom.Targets.Repair
