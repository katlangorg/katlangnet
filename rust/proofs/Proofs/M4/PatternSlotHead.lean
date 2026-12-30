import Proofs.M4.PatternSlotItems

/-! A successful arity read establishes that the actual header
was allocated. Signature repair may rewrite its binders, never
the address handed to the clause callback. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations
open Ownership (total)

theorem find_family (p : Parser) (start) :
    Balanced p.tree p.stack (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨v,push,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨⟨⟨le_rfl,fun old => ⟨old.nested,?_⟩⟩,id⟩,?_⟩
    · intro g hit
      change g ∈ v.val at hit
      rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
      rcases hit with seen|rfl
      · exact old.groups g seen
      simp [Group,alloc.vec.Vec.new]
    apply Free.flow
    change Quiet p.tree {p.tree with groups := v}
    constructor
    intro k
    simp [spent,slots,heads,fee,total,Host.pushedAny push,alloc.vec.Vec.new]
  cases Result.ok_injective run
  exact Stage.refl _ _

theorem signature {p q : Parser} {text root pos facts}
    (call : signatures.Parser.signature p text root pos = .ok (facts,q)) :
    Funded p.tree p.stack q.tree q.stack ∧ root.val < q.tree.patterns.val.length := by
  have stable : Targets.Repair.Stable (Fixed p.tree) := fun h step => h.trans (rebound step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Update.refl _) call
  refine ⟨by rw [same];exact kept.flow _,?_⟩
  apply Nat.lt_of_lt_of_le _ kept.size
  rw [signatures.Parser.signature] at call
  obtain ⟨_,read,_⟩ := returned call
  rw [raw.Tree.arity] at read
  obtain ⟨_,get,_⟩ := returned read
  simp only [raw.Tree.pattern_list,fetch,RustM2.deref_val,bind_ok] at get
  cases hit : p.tree.patterns.val[root.val]? with
  | none => simp [hit] at get
  | some => exact (List.getElem?_eq_some_iff.mp hit).choose

theorem output_marker (p : Parser) (pos clause) :
    Balanced p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' budget_step

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text) (start : groups.HeadStart) :
    Spending p.tree p.stack (some start.parameters) (groups.Parser.finish_head p text start) := by
  intro q run
  rw [groups.Parser.finish_head] at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨⟨_,_⟩,u⟩,read,run⟩ := returned run
    obtain ⟨⟨_,v⟩,mark,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,recovered⟩,_,run⟩ := returned run
    obtain ⟨⟨_,w⟩,found,run⟩ := returned run
    obtain ⟨⟨z,_⟩,update,run⟩ := returned run
    have unchanged : Funded w.tree w.stack z.tree z.stack := by
      cases recovered
      · obtain ⟨⟨_,_⟩,_,update⟩ := returned update
        obtain ⟨⟨⟨_,_⟩,_⟩,_,update⟩ := returned update
        cases Result.ok_injective update
        exact Stage.refl _ _
      cases Result.ok_injective update
      exact Stage.refl _ _
    obtain ⟨⟨_,t⟩,create,run⟩ := returned run
    obtain ⟨next,queue,run⟩ := returned run
    obtain ⟨first,inside⟩ := signature read
    have second : Funded u.tree u.stack v.tree v.stack := output_marker _ _ _ _ mark
    have third : Funded v.tree v.stack w.tree w.stack := find_family _ _ _ found
    have rest := ((second.trans third).trans unchanged).trans ((bundle create).flow z.stack)
    have scheduled : Stage t z.stack next.tree next.stack (some start.parameters) := by
      rw [Parser.body] at queue
      obtain ⟨_,push,queue⟩ := returned queue
      cases Result.ok_injective queue
      exact Stage.push push (inside.trans_le rest.tree.size)
    exact ((first.trans rest).thenUse scheduled).trans (expr next _ q run)

theorem begin_head (p : Parser) (table pos first close pub) :
    Balanced p.tree p.stack (groups.Parser.begin_head p table pos first close pub) := by
  intro q run
  rw [groups.Parser.begin_head] at run
  obtain ⟨⟨i,t⟩,create,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,queue,run⟩ := returned run
  have mid : Funded p.tree p.stack u.tree u.stack := by
    rw [Parser.body] at queue
    obtain ⟨_,push,queue⟩ := returned queue
    cases Result.ok_injective queue
    exact Stage.allocate create (Stage.push push trivial)
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact mid
  exact mid.trans (pattern_item _ _ _ run)

theorem named (p : Parser) (text scope pub close) :
    Balanced p.tree p.stack (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | budget_step

theorem reserved_literal (p : Parser) (stop) :
    Balanced p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open declarations

theorem find_family (p : Parser) (start) :
    Stays p.tree p.stack (groups.Parser.find_family p start) :=
  fun q get => (Claims.Pass.find_family p start q get).toFlow

theorem signature {p q : Parser} {text root pos facts}
    (call : signatures.Parser.signature p text root pos = .ok (facts,q)) :
    Flow p.tree p.stack q.tree q.stack ∧ root.val < q.tree.patterns.val.length := by
  obtain ⟨step,index⟩ := Claims.Pass.signature call
  exact ⟨step.toFlow,index⟩

theorem output_marker (p : Parser) (pos clause) :
    Stays p.tree p.stack (declarations.Parser.output_marker p pos clause) :=
  fun q get => (Claims.Pass.output_marker p pos clause q get).toFlow

theorem finish_head (p : Parser) (text start) :
    Stays p.tree p.stack (groups.Parser.finish_head p text start) :=
  fun q get => (Claims.Pass.finish_head p text start q get).toFlow

theorem begin_head (p : Parser) (table pos first close pub) :
    Stays p.tree p.stack (groups.Parser.begin_head p table pos first close pub) :=
  fun q get => (Claims.Pass.begin_head p table pos first close pub q get).toFlow

theorem named (p : Parser) (text scope pub close) :
    Stays p.tree p.stack (declarations.Parser.named p text scope pub close) :=
  fun q get => (Claims.Pass.named p text scope pub close q get).toFlow

theorem reserved_literal (p : Parser) (stop) :
    Stays p.tree p.stack (declarations.Parser.reserved_literal p stop) :=
  fun q get => (Claims.Pass.reserved_literal p stop q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
