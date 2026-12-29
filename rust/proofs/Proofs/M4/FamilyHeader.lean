import Proofs.M4.FamilyPatterns

/-! Entering a head remembers a fresh parameter-list index. Neither
signature repairs nor output markers can alter the reserved families. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

variable {p q : Parser} {xs : List Action} {t : Units}

theorem output_marker {pos clause m}
    (call : declarations.Parser.output_marker p pos clause = .ok (m,q)) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ q.declarations = p.declarations := by
  rw [declarations.Parser.output_marker] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  case isFalse => cases Result.ok_injective call;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  case isFalse => cases Result.ok_injective call;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl⟩

theorem signature {root pos facts} (ok : Checked t p xs)
    (call : signatures.Parser.signature p t root pos = .ok (facts,q)) :
    q.stack = p.stack ∧ Checked t q xs := by
  have stable : Targets.Repair.Stable (fun a =>
      Contents t a (active p.declarations.tables.val xs)) :=
    fun h step => rebind step h
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable ok.written call
  have tables : q.declarations = p.declarations := by
    rw [signatures.Parser.signature] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_,_,_,_,_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · split at call
      · obtain ⟨_,_,call⟩ := returned call
        obtain ⟨⟨_,_,_,_,_,_⟩,_,call⟩ := returned call
        cases Result.ok_injective call;rfl
      cases Result.ok_injective call;rfl
    cases Result.ok_injective call;rfl
  refine ⟨same,?_⟩
  rw [Checked,tables]
  exact ⟨ok.slots,ok.tasks,kept⟩

theorem begin_head {i : Usize} {slot start close pub} (prior : Machine.Pending p.stack xs)
    (ok : Checked t p xs) (own : i.val ∈ levels xs)
    (call : groups.Parser.begin_head p i slot start close pub = .ok q) : At t q := by
  rw [groups.Parser.begin_head] at call
  obtain ⟨⟨id,b⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨u,plan,call⟩ := returned call
  have ready : At t u := by
    rw [Parser.body] at plan
    obtain ⟨_,push,plan⟩ := returned plan
    cases Result.ok_injective plan
    have change : Keeps p.tree b := by
      rw [raw.Tree.parameters] at make
      obtain ⟨_,_,make⟩ := returned make
      cases Result.ok_injective make
      apply Keeps.same <;> rfl
    rw [raw.Tree.parameters] at make
    obtain ⟨_,add,make⟩ := returned make
    cases Result.ok_injective make
    refine ⟨_,Targets.pushed prior push,ok.slots,⟨⟨push_slot add,own⟩,ok.tasks⟩,?_⟩
    exact change ok.written
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call;exact ready
  exact pattern_item u _ q call ready

end RustM4.ParserRoom.Registry.Pass
