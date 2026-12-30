import Proofs.M4.SettlementKeys
import Proofs.M4.RootReturns

/-! Storage obligations of the structural census. Branch-only names
and the first public declaration have separate indexes. Insertion
preserves the key count on both a duplicate and a fresh name. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

structure Keys (f : Facts) (count : Nat) : Prop where
  size : f.summaries.val.length = count
  candidates : Aligned f.candidates
  absent : Aligned f.absent
  branches : Aligned f.branch_names
  recovered : Aligned f.recovered
  offered : Aligned f.offered
  provided : Aligned f.offers.provided
  answers : Aligned f.offers.answers

variable {f t : Facts} {bound : Nat}

theorem Keys.fresh {p} (call : Facts.empty p = .ok f) : Keys f 0 := by
  obtain ⟨_,u,unit,_⟩ := empty Unit
  obtain ⟨_,m,member,_⟩ := empty graph.Member
  obtain ⟨_,r,resolution,_⟩ := empty Resolution
  simp only [Facts.empty,opens.Offers.new,u,m,r,bind_ok] at call
  cases Result.ok_injective call
  exact ⟨rfl,unit,unit,unit,member,member,unit,resolution⟩

private theorem recoveryKeys (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance)
    (props : alloc.vec.Vec graph.Member) :
    ∀ x repeated i, Keys x bound → Returns (fun p : Facts × graph.Instance × Bool => Keys p.1 bound)
      (Facts.duplicates_loop0 x g s id props repeated i) := by
  apply Facts.duplicates_loop0.fixpoint_induct g s id props
    (motive := fun loop => ∀ x repeated i, Keys x bound →
      Returns (fun p => Keys p.1 bound) (loop x repeated i))
  · frame_admissible
  · intro loop ih x repeated i h p run
    dsimp only at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih _ _ _ h _ run
      | some m =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨first,_,run⟩ := returned run
        cases first with
        | none => exact ih _ _ _ h _ run
        | some a =>
          dsimp only at run
          split at run
          · obtain ⟨⟨_,k⟩,write,run⟩ := returned run
            refine ih {x with recovered := k} _ _ ?_ _ run
            exact ⟨h.size,h.candidates,h.absent,h.branches,h.recovered.inserted write,
              h.offered,h.provided,h.answers⟩
          exact ih _ _ _ h _ run
    cases Result.ok_injective run
    exact h

private theorem publicEntries (g : graph.Graph) (id : graph.Instance) :
    ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (Facts.duplicates_loop1 it x g id) := by
  apply Facts.duplicates_loop1.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨⟨_,k⟩,write,run⟩ := returned run
        refine ih _ {x with offered := k} ?_ _ run
        exact ⟨h.size,h.candidates,h.absent,h.branches,h.recovered,
          h.offered.inserted write,h.provided,h.answers⟩
      exact ih _ _ h _ run

theorem Keys.duplicates {g s id} (h : Keys f bound) (call : Facts.duplicates f g s id = .ok t) :
    Keys t bound := by
  rw [Facts.duplicates] at call
  obtain ⟨a,_,call⟩ := returned call
  obtain ⟨⟨v,j,flag⟩,check,call⟩ := returned call
  have indexed : Keys v bound := recoveryKeys g s id a.properties _ _ _ h _ check
  cases flag with
  | false => cases Result.ok_injective call; exact indexed
  | true =>
    obtain ⟨it,_,call⟩ := returned call
    exact publicEntries g j it v indexed _ call

end RustM4.Lookup.Census
