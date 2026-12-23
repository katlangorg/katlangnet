import Proofs.ClauseLaw
import Proofs.Fragment.Store
import Proofs.Projection.Terms
import Proofs.ReadUnique

/-! The grouping field stored by the extracted parser selects the result prescribed by the live model. -/

namespace RustM3.Clauses

open Aeneas.Std katlang_kernel RustM2

open parser parser.declarations parser.declarations.groups Storage
open Fragment (clausesAt writableGroup setGroup)
open Projection (bind_value)

variable {m q : Parser} {id : raw.Group} {g : raw.Clauses}
  {a : Syntax.Arm} {arms : List Syntax.Arm}

def parameters : Syntax.Arm → List Syntax.Pattern
  | .mk h _ => h.parameters

theorem branches {cs : List raw.Clause} {bs} (h : Reads m.tree (.branches cs) (.branches bs)) :
    cs.length = bs.length := by
  induction cs generalizing bs with
  | nil => cases h; rfl
  | cons c cs ih =>
    cases h with
    | branches_cons _ t => simp [ih t]

structure File (m : Parser) (id : raw.Group) (g : raw.Clauses) (a : Syntax.Arm) (arms : List Syntax.Arm) : Prop where
  position : m.tree.groups.val[id.val]? = some g
  ungrouped : g.grouping = .Conditional
  members : Reads m.tree (.branches g.branches.val) (.branches (a :: arms))
  classified : arms = [] → ∃ f k, m.declarations.families.val[id.val]? = some f ∧
    f.facts.val[0]? = some k ∧ k.ordinary = allEligible (parameters a)

private theorem checked {i b} (r : Parser.check_arities m id i b = .ok q) : q.tree = m.tree := by
  rw [Parser.check_arities] at r
  obtain ⟨_,_,next⟩ := bind_value r
  obtain ⟨_,_,next⟩ := bind_value next
  obtain ⟨_,_,next⟩ := bind_value next
  obtain ⟨_,_,next⟩ := bind_value next
  obtain ⟨_,_,next⟩ := bind_value next
  simp at next
  rw [←next]

private theorem afterwards (r : reader.Reader) (reference : Option Usize)
    (run : (match reference with
    | none => Result.ok {m with input := r}
    | some i => do
      let p ← Parser.check_arities {m with input := r} id i false
      Parser.check_arities p id i true) = .ok q) : q.tree = m.tree := by
  cases reference with
  | none => simp at run; rw [←run]
  | some i =>
    obtain ⟨p,h,g⟩ := bind_value run
    exact (checked g).trans (checked (m := {m with input := r}) h)

/- The only possible change to this family's branch tree is the
grouping tag. The other branch of the extracted decision only reports
diagnostics and checks arities. -/
set_option maxHeartbeats 2600000 in
theorem stored (h : File m id g a arms) (run : Parser.complete_group m id = .ok q) :
    q.tree.groups.val[id.val]? = some {g with grouping := kind (a :: arms)} := by
  have len := branches (m := m) h.members
  have count : alloc.vec.Vec.len g.branches = 1#usize ↔ arms = [] := by
    simp [eqval,len]
  simp only [Parser.complete_group,clausesAt h.position,bind_ok] at run
  have same (equal : q.tree = m.tree) (tag : kind (a :: arms) = .Conditional) :
      q.tree.groups.val[id.val]? = some {g with grouping := kind (a :: arms)} := by
    rw [equal,h.position,tag,←h.ungrouped]
  by_cases one : arms = []
  · obtain ⟨f,k,pos,first,correct⟩ := h.classified one
    have family : Declarations.family m.declarations id = .ok f := by
      simp [Declarations.family,readAt,pos]
    have fact : Family.impl.facts f 0#usize = .ok k := by
      simp [Family.impl.facts,readAt,first]
    simp only [ite_eq_left (count.mpr one),family,fact,bind_ok,correct] at run
    by_cases ordinary : allEligible (parameters a) = true
    · simp [ordinary,writableGroup h.position] at run
      have tag : kind (a :: arms) = .Ordinary := by
        cases a; simp only [parameters] at ordinary; simp [kind,one,ordinary]
      rw [← run,tag]
      exact Arena.written h.position _
    · rw [ite_eq_right ordinary] at run
      apply same _ (by cases a; simp only [parameters] at ordinary; simp [kind,one,ordinary])
      obtain ⟨_,_,n⟩ := bind_value run
      obtain ⟨_,_,n⟩ := bind_value n
      obtain ⟨⟨_,_⟩,_,n⟩ := bind_value n
      obtain ⟨r,_,n⟩ := bind_value n
      exact afterwards (id := id) (m := m) r f.reference n
  · rw [ite_eq_right (mt count.mp one)] at run
    apply same _ (by cases a; cases arms <;> first | contradiction | rfl)
    obtain ⟨_,_,n⟩ := bind_value run
    obtain ⟨_,_,n⟩ := bind_value n
    obtain ⟨⟨_,_⟩,_,n⟩ := bind_value n
    obtain ⟨r,_,n⟩ := bind_value n
    obtain ⟨y,_,n⟩ := bind_value n
    exact afterwards (id := id) (m := m) r y.reference n

theorem production {i lower bs} (h : File m id g a arms)
    (obs : List.Forall₂ (Branch i lower) (a :: arms) bs) (run : Parser.complete_group m id = .ok q) :
    ∃ c, q.tree.groups.val[id.val]? = some c ∧
      Produces c.grouping bs (KatLang.Algorithm.elaborateClauseGroup bs) :=
  ⟨_,stored h run,authority obs⟩

end RustM3.Clauses
