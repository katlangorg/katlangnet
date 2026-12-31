import Proofs.M4.SourceOwnerPass
import Proofs.M4.ShellBudget

/-! Recover the exact interval boundaries at the start of the
declaration loop. Its workspace is the unused part of the original
allocation budget. No spare space is required of the final graph. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering RustM2

variable {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
  {cap : Usize} {profile : reader.Profile}

theorem declaration_batches (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (count : Counted g) (fit : Budget unit g t d)
    (zero : Ownership.containsRows g 0#usize [])
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    ∃ a jobs, a.bodies.val.length = g.bodies.val.length + d.tree.bodies.val.length ∧
      a.nodes.val.length = g.nodes.val.length + d.tree.nodes.val.length ∧
      Batches (baseOf unit g) d.tree a h g.bodies.val.length d.tree.bodies.val jobs := by
  obtain ⟨a,prior,_,names,_,words,bodies,next,members,_,slots,old,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have unused (j : Nat) (low : g.bodies.val.length ≤ j) (high : j < a.bodies.val.length) :
      ∃ b, a.bodies.val[j]? = some b ∧ Empty b := by
    have inside : j - g.bodies.val.length < d.tree.bodies.val.length := by omega
    simpa only [Nat.add_sub_of_le low] using slots _ _ (List.getElem?_eq_getElem inside)
  have initial : Prepared a (total d.tree d.tree.bodies.val + 0) := by
    refine ⟨names,?_,?_⟩
    · intro i b hit
      rw [members]
      by_cases low : i.val < g.bodies.val.length
      · rw [old _ low] at hit
        exact count _ _ hit
      obtain ⟨_,get,blank⟩ := unused _ (Nat.le_of_not_gt low)
        (List.getElem?_eq_some_iff.mp hit).choose
      cases Option.some.inj (hit.symm.trans get)
      simp [blank.2.1]
    obtain ⟨_,_,_,_,_,_,_⟩ := fit.reserve
    have lengths := And.intro sizes.nodes (And.intro sizes.rows sizes.patterns)
    obtain ⟨_,_,_⟩ := lengths
    rw [Nat.add_zero]
    have := congrArg (fun v : Vec graph.Property => v.val.length) members
    constructor <;> omega
  have clear : Blank a g.bodies.val.length d.tree.bodies.val.length := by
    intro i low high
    obtain ⟨b,get,blank⟩ := unused i.val low (by omega)
    exact ⟨b,get,blank.2.1⟩
  have fresh : Fresh a (touched (baseOf unit g) d.tree d.tree.bodies.val) := by
    intro j mem
    obtain ⟨k,eq,low,_⟩ := (ParserRoom.Shells.links read).1.edited mem
    obtain ⟨b,get,blank⟩ := slots _ _ (List.getElem?_eq_getElem low)
    rw [eq]
    exact ⟨b,get,blank.1,blank.2.2.1⟩
  obtain ⟨v,atV,nil⟩ := zero
  have empty : Ownership.containsRows a 0#usize [] := ⟨v,prior.rows _ _ atV,nil⟩
  obtain ⟨_,_,jobs,stored⟩ := owner_pass (it := enumerated d.tree.bodies)
    (iterates d.tree.bodies) fit.members (by simp [enumerated,baseOf])
    bodies.ge initial clear fresh fit.separate empty pass
  exact ⟨a,jobs,bodies,sizes.nodes,stored⟩

end RustM4.SourceAdmission.SourceBranches.Expansion
