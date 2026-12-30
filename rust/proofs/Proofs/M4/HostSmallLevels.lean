import Proofs.M4.HostSmallArcs

/-! A retained lexical owner needs both a nonempty member list and
a name read at the head of an alias. With eight units there is room
for at most one such owner, and then for no parent level. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}

private theorem member_cost {m : graph.Name} (hit : (declared g i m).isSome) :
    ∃ b, body g i = some b ∧ 0 < fields b ∧ 0 < g.members.val.length := by
  obtain ⟨k,read⟩ := Option.isSome_iff_exists.mp hit
  cases get : body g i with
  | none => simp [declared,get] at read
  | some b =>
    obtain ⟨_,mem,_,there,_⟩ := declared_member get read
    have := List.length_pos_of_mem mem
    have := (List.getElem?_eq_some_iff.mp there).choose
    exact ⟨b,rfl,by unfold fields; omega,by omega⟩

private theorem alias_cost (table : Table g d) {t} (tar : target g j = some t) :
    0 < g.bodies.val.length ∧ (0 < g.levels.val.length → 2 ≤ g.bodies.val.length) := by
  cases get : body g j with
  | none => simp [target,get] at tar
  | some b =>
    have pos := (List.getElem?_eq_some_iff.mp (show g.bodies.val[j.val]? = some b from get)).choose
    refine ⟨by omega,?_⟩
    intro level
    obtain ⟨a,stored,kind⟩ := table.views _ _ (List.getElem?_eq_getElem level)
    have slot := (List.getElem?_eq_some_iff.mp stored).choose
    by_contra few
    have eq : j.val = (g.levels.val[0]'level).view.val := by omega
    unfold body at get
    rw [eq,stored] at get
    cases get
    simp [target,body,eq,stored,kind] at tar

private theorem single_slot {bs : List graph.Algorithm} {m n : Nat} {b c : graph.Algorithm}
    (total : (bs.map fields).sum ≤ 1) (first : bs[m]? = some b) (second : bs[n]? = some c)
    (left : 0 < fields b) (right : 0 < fields c) : m = n := by
  induction bs generalizing m n with
  | nil => simp at first
  | cons a bs ih =>
    rw [List.map_cons,List.sum_cons] at total
    cases m <;> cases n
    · rfl
    · rename_i n
      cases Option.some.inj first
      have := single fields (List.mem_of_getElem? (show bs[n]? = some c from second))
      omega
    · rename_i m
      cases Option.some.inj second
      have := single fields (List.mem_of_getElem? (show bs[m]? = some b from first))
      omega
    exact congrArg Nat.succ (ih (by omega) first second)

theorem active (small : Short g) (stored : Host.Storage.Stored g) (table : Table g d)
    (hit : Listed g d root i) :
    g.levels.val = [] ∧ ∀ j, Listed g d root j → j = i := by
  obtain ⟨_,_,_,_,_,tar,⟨_,_,_,_,get,_⟩,prop⟩ := hit
  obtain ⟨a,atA,le,entries⟩ := member_cost prop
  obtain ⟨bodies,two⟩ := alias_cost table tar
  have cost := single fields (List.mem_of_getElem?
    (show g.bodies.val[i.val]? = some a from atA))
  have words := (List.getElem?_eq_some_iff.mp get).choose
  have budget := (units small).1
  have groups := stored.groups
  refine ⟨List.length_eq_zero_iff.mp (by omega),?_⟩
  rintro j ⟨_,_,_,_,_,_,_,there⟩
  obtain ⟨b,atB,positive,_⟩ := member_cost there
  apply UScalar.eq_of_val_eq
  by_cases few : g.bodies.val.length ≤ 1
  · unfold body at atA atB
    have := (List.getElem?_eq_some_iff.mp atA).choose
    have := (List.getElem?_eq_some_iff.mp atB).choose
    omega
  exact single_slot (bs := g.bodies.val) (by omega) atB atA positive le

end RustM4.HostRules.Small
