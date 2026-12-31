import Proofs.M4.SourceFrontierScope
import Proofs.M4.UseTail
import Proofs.M4.FamilyRecords

/-! A clause joins the list of its unfinished family. Its new body
remains a root until complete_groups publishes the family in its
scope. The registry counts each suspended family once and keeps
these handles disjoint from the declarations already published. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

def families (ts : Registry.Directory) (xs : List Action) : List raw.Group :=
  (Registry.levels xs).flatMap fun i => (ts[i]?.map (·.order.val)).getD []

def waiting (a : raw.Tree) (gs : List raw.Group) :=
  declared a (gs.map raw.Declaration.Clauses)

theorem family_handles (ts : Registry.Directory) (xs : List Action) :
    (families ts xs).map (·.val) = Registry.active ts xs := by
  rw [families,List.map_flatMap,Registry.active]
  apply congrArg (fun f : Nat → List Nat => (Registry.levels xs).flatMap f)
  funext k
  unfold Registry.order
  cases ts[k]? <;> rfl

theorem registry {w : Driver.SourceFile} {p : Parser} {s : katlang_kernel.parser.Stack}
    {x : Action} {xs : List Action} (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (pending : Machine.Pending s xs) :
    Registry.Account w.text p.tree p.declarations.tables.val (x :: xs) := by
  let d : raw.Document := ⟨p.input.tape.tokens,w.initial.numbers,p.tree,none,
    p.input.notes,p.input.first_reserved,none⟩
  obtain ⟨ys,parts,ok⟩ := Registry.State.pop (Registry.reached (d := d) rfl seen) pop
  cases Uses.one_stack parts pending
  exact ok

theorem sole_family {gs : List raw.Group} {g : raw.Group}
    (once : (gs.map (·.val)).Nodup) (present : g.val ∈ gs.map (·.val)) (i : raw.Body) :
    (gs.map raw.Declaration.Clauses).filterMap (fun d => match d with
      | .Clauses j => if j = g then some (Job.body i) else none
      | _ => none) = [.body i] := by
  suffices ∀ ys : List raw.Group, (ys.map (·.val)).Nodup →
      (ys.map raw.Declaration.Clauses).filterMap (fun d => match d with
        | .Clauses j => if j = g then some (Job.body i) else none
        | _ => none) = if g.val ∈ ys.map (·.val) then [.body i] else [] by
    simpa only [present,ite_true] using this gs once
  intro ys
  induction ys with
  | nil => simp
  | cons j ys ih =>
    intro unique
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    by_cases same : j = g
    · subst j
      simp only [List.map_cons,List.filterMap_cons,ite_true,ih tail,List.mem_cons,
        true_or,absent,ite_false]
    have other : g.val ≠ j.val := fun e => same (UScalar.eq_of_val_eq e.symm)
    simp only [List.map_cons,List.filterMap_cons,same,ite_false,ih tail,List.mem_cons,
      other,false_or]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
