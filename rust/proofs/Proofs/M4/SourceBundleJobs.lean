import Proofs.M4.SourceBundlePaths

/-! A bundle can be owned by a pending callback before it belongs
to a scope. A row added there becomes one waiting root. The other
jobs and all their operands retain their identities. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser SourceFormJobs SourceDeclaredJobs
open SourceImage.Discovery (Job)

def buffer : Action → Option raw.Bundle
  | .Expr (.Brackets _ i _) => some i
  | .Body (.Property _ _ _ _ i) => some i
  | .Body (.Clause c) => some c.rows
  | .Body (.Assignment d) => some d.rows
  | .Body (.Target o) | .Body (.More o) => some o.items
  | _ => none

def operand : raw.Form → Option raw.Bundle
  | .Capture i | .List i | .Select _ i | .Call _ i => some i
  | .Dot _ _ args _ => args
  | _ => none

variable {a b : raw.Tree} {out : raw.Bundle} {n : raw.Node} {xs : List Action}

theorem AddedRow.arguments (edit : AddedRow a b out n) (f : raw.Form)
    (free : operand f ≠ some out) : uses b f = uses a f := by
  have other (k : raw.Bundle) (h : some k ≠ some out) : rows b k = rows a k :=
    edit.same k (fun e => h (congrArg some e))
  cases f with
  | Capture | List => exact other _ free
  | Call | Select => simp only [uses,other _ free]
  | Comparison => rw [edit.shape]; rfl
  | Dot _ _ args _ =>
    cases args with
    | none => rfl
    | some => simp only [uses,other _ free]
  | _ => rfl

theorem AddedRow.still (edit : AddedRow a b out n) (x : Action)
    (free : buffer x ≠ some out) : held b x = held a x := by
  have other (k : raw.Bundle) (h : some k ≠ some out) : rows b k = rows a k :=
    edit.same k (fun e => h (congrArg some e))
  cases x with
  | Expr e =>
    cases e with
    | Brackets => simp only [held,other _ free]
    | Compare _ c _ _ => cases c <;> rw [edit.shape] <;> rfl
    | Body d _ _ => cases d <;> rw [edit.shape] <;> rfl
    | _ => rfl
  | Body d => cases d <;> first | rfl | exact other _ free
  | _ => rfl

private theorem fixed (edit : AddedRow a b out n) (idle : ∀ x ∈ xs, buffer x ≠ some out) :
    xs.flatMap (held b) = xs.flatMap (held a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,edit.still x (idle _ (.head _)),
      ih (fun y mem => idle y (.tail _ mem))]

private theorem unique (edit : AddedRow a b out n) {x : Action} (active : buffer x = some out) :
    held b x = held a x ++ [.row n] := by
  cases x with
  | Expr e =>
    cases e <;> simp [buffer] at active
    subst out
    rw [held,held,edit.appends,List.append_assoc]
  | Body d =>
    cases d <;> simp [buffer] at active
    all_goals subst out; exact edit.appends
  | _ => cases active

theorem AddedRow.pending (edit : AddedRow a b out n) (pre post : List Action) (x : Action)
    (active : buffer x = some out)
    (idle : ∀ y ∈ pre ++ post, buffer y ≠ some out) :
    (saved b (pre ++ x :: post)).Perm (.row n :: saved a (pre ++ x :: post)) := by
  rw [saved,saved,List.flatMap_append,List.flatMap_append,List.flatMap_cons,List.flatMap_cons,
    fixed edit (fun y mem => idle y (List.mem_append_left post mem)),
    fixed edit (fun y mem => idle y (List.mem_append_right pre mem)),unique edit active]
  simp only [List.append_assoc,List.singleton_append]
  rw [←List.append_assoc,←List.append_assoc (pre.flatMap (held a))]
  exact List.perm_middle

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
