import Proofs.M4.SourceGroupUpdate
import Proofs.M4.SourceDeclarationRoots

/-! Completing a family may change its classification. The pending
branch handles are unchanged until the owner adopts that family.
Use the remaining suffix in the table's own order. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser SourceDeclaredJobs SourceImage.Discovery

variable {a b t base : raw.Tree} {xs : List Job} {i : raw.Body}
  {initial ks : List raw.Group} {k : raw.Group}

private theorem kept_groups (branches : ∀ j : Nat,
    b.groups.val[j]?.map (·.branches) = a.groups.val[j]?.map (·.branches)) :
    destinations b = destinations a := by
  funext d
  cases d with
  | Clauses id =>
    have eq := branches id.val
    cases left : b.groups.val[id.val]? <;> cases right : a.groups.val[id.val]? <;>
      simp only [destinations,left,right,Option.map_some,Option.map_none,Option.some.injEq,
        Option.getD_some] at eq ⊢
    all_goals first | contradiction | rw [eq]
  | _ => rfl

structure Drain (base : raw.Tree) (initial : List raw.Group) (xs : List Job)
    (a : raw.Tree) (ks : List raw.Group) : Prop where
  held : ∀ ys, saved a ys = saved base ys
  groups : destinations a = destinations base
  count : Frontier base (waiting base initial ++ xs) → Frontier a (waiting base ks ++ xs)
  paths : Covers base (waiting base initial ++ xs) → Covers a (waiting base ks ++ xs)

theorem Drain.start (base initial xs) : Drain base initial xs base initial :=
  ⟨fun _ => rfl,rfl,id,id⟩

theorem Drain.step (owner : Job.body i ∈ xs) (old : Drain base initial xs a (k :: ks))
    (shape : b = {a with groups := b.groups})
    (branches : ∀ j : Nat, b.groups.val[j]?.map (·.branches) = a.groups.val[j]?.map (·.branches))
    (write : raw.Tree.declare b i (.Clauses k) = .ok t) :
    Drain base initial xs t ks := by
  have kept := kept_groups branches
  obtain ⟨savedEq,preserve,move⟩ := update_groups (xs := waiting base (k :: ks) ++ xs)
    shape (fun _ _ d _ => congrFun kept d)
  obtain ⟨frame,count,paths⟩ := declared_roots write
    (List.mem_append_right (waiting base ks) owner)
  have groups := kept.trans old.groups
  have split : declared b [.Clauses k] ++ (waiting base ks ++ xs) =
      waiting base (k :: ks) ++ xs := by
    simp only [waiting,declared,groups,List.map_cons,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.append_assoc]
  refine ⟨?_,?_,fun prior => count (by rw [split]; exact preserve (old.count prior)),
    fun prior => paths (by rw [split]; exact move (old.paths prior))⟩
  · intro ys
    rw [frame]
    exact (saved_of_rows (a := b) (b := {b with bodies := t.bodies}) (fun _ => rfl) rfl ys).trans
      ((savedEq ys).trans (old.held ys))
  rw [frame]
  exact Eq.trans (show destinations {b with bodies := t.bodies} = destinations b by
    funext d; cases d <;> rfl) groups

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
