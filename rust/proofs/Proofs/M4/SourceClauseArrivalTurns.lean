import Proofs.M4.SourceClauseArrivalSurveys

/-! All the turns of a selection together spend at most the space in the resulting pattern table. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.rounds

variable {x : Ledger g} {z : Ledger h} {r b : Reading} {sys : signature.System}
  {m n : budget.Meter} {keys : Slice signature.Key} {vs : Slice (Option signature.Answer)}
  {ks : List signature.Key} {ys : List (Option signature.Answer)} {o : Option signature.Answer}
  {P : Credit}

open signature.select
variable {c d : signature.Selection}

private theorem new_cells {r : Reading} (run : Reading.new sys = .ok r) :
    ∀ a ∈ r.cells.val, a = none := by
  suffices all : ∀ it classes v u w, (∀ a ∈ v.val, a = none) →
      Returns (fun p => ∀ a ∈ p.2.1.val, a = none)
        (Reading.new_loop it classes v u w) by
    unfold Reading.new at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,call,run⟩ := returned run
    cases Result.ok_injective run
    refine all _ _ _ _ _ ?_ _ call
    simp
  apply Reading.new_loop.fixpoint_induct
    (motive := fun loop => ∀ it classes v u w, (∀ a ∈ v.val, a = none) →
      Returns (fun p => ∀ a ∈ p.2.1.val, a = none) (loop it classes v u w))
  · frame_admissible
  intro loop ih it classes v u w ok out call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some =>
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    refine ih _ _ _ _ _ ?_ _ call
    rw [Host.pushedAny push]
    intro a hit
    exact (List.mem_append.mp hit).elim (ok _) List.mem_singleton.mp

private theorem turns (s f t known order) : ∀ c g m r i (x : Ledger g), ReadyFor x c r →
    Returns (fun p => Continued x p.1 p.2.1 p.2.2.2)
      (Selection.select_loop1 c g s f t m known r order i) := by
  apply Selection.select_loop1.fixpoint_induct s f t known order
    (motive := fun loop => ∀ c g m r i (x : Ledger g), ReadyFor x c r →
      Returns (fun p => Continued x p.1 p.2.1 p.2.2.2) (loop c g m r i))
  · frame_admissible
  intro loop ih c g m r i x ok out call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok.refl
  | some =>
    obtain ⟨o,_,call⟩ := returned call
    cases o with
    | none => simp at call
    | some =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,one,call⟩ := returned call
      have after := survey ok one
      obtain ⟨c2,two,call⟩ := returned call
      have ready : ReadyFor x c2 r := by
        split at two
        · exact boundaries after two
        split at two
        · exact boundaries after two
        cases Result.ok_injective two
        exact after
      obtain ⟨⟨_,_,_,_⟩,run,call⟩ := returned call
      obtain ⟨y,step,next⟩ := unit ready run
      obtain ⟨⟨_,_⟩,write,call⟩ := returned call
      have recorded := turn next write
      simp only [uncurry_apply_pair] at call
      split at call
      · obtain ⟨_,_,call⟩ := returned call
        exact (ih _ _ _ _ _ y recorded out call).before step
      split at call
      · obtain ⟨_,remove,call⟩ := returned call
        cases Result.ok_injective call
        exact ⟨y,step,discard recorded remove⟩
      cases Result.ok_injective call
      exact ⟨y,step,recorded⟩

theorem selected {f t} (ok : Sound g) (zero : Flat g 0) (good : Bare g c.system)
    (blank : ∀ a ∈ c.answers.val, a = none)
    (call : Selection.select c g s f t m = .ok (d,h,n)) (walks : SourceFinalSurvey.Heads d h) :
    Invoice h d := by
  obtain ⟨price,rates⟩ := ok
  let x : Ledger g := ⟨price,fun _ => 0,rates,by intro keys _; simp [total]⟩
  have empty : Listed x.allows c.answers.val := by
    intro i a hit
    cases blank _ (List.mem_of_getElem? hit)
  unfold Selection.select at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · cases Result.ok_injective call
    exact x.invoice walks empty
  obtain ⟨r,new,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  have ready : ReadyFor x {c with ranges := v} r :=
    ⟨good,zero,empty,fun _ _ hit => by cases new_cells new _ (List.mem_of_getElem? hit)⟩
  obtain ⟨y,_,next⟩ := turns _ _ _ _ _ _ _ _ _ _ x ready _ run
  exact y.invoice walks next.2.2.1

end RustM4.Configured.SourceClauseArrival.Nesting
