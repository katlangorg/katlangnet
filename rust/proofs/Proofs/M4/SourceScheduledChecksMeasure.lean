import Proofs.M4.SourceScheduledChecksCalls
import Proofs.M4.SourceWalk
import Proofs.M4.SourceScheduleStamp
import Proofs.M4.SourceScheduleBounds
import Proofs.M4.SourceParserActions

/-! The program after resolution keeps the bodies, members and names of
the loaded one. Its rewritten expressions, rows and chains are bounded by
the arena. That is all the second preflight reads, with or without an
accepted answer. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel Host.Storage SourceImage.PropertyOwners
  SourceAdmission.SourceBranches Clauses Access.Root

variable {l : Loaded} {a b : Analysis} {d : materialization.Deferred} {g : graph.Graph}

private theorem kept {a b} (call : report_prefix a = .ok b) : b.root = a.root := by
  rw [report_prefix] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      rfl
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

private theorem rooted {root} (call : resolve a root = .ok b) : b.root = a.root := by
  rw [resolve] at call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      rfl
  all_goals
    split at call
    · obtain ⟨_,recover,call⟩ := returned call
      cases Result.ok_injective call
      have same := kept recover
      exact same
    cases Result.ok_injective call
    rfl

private theorem begun {old root} (run : katlang_kernel.begin l = .ok (a,old,root)) :
    a.program = l.program ∧ a.root = l.root := by
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

/-- What the later calls may read in the program and its tables. -/
structure Sized (l : Loaded) (g : graph.Graph) : Prop where
  arena : Schedule.Arena g
  stable : Access.Placement.Stable l.program g
  listed : Listed g
  once : Distinct g
  arms : SourceFields.Short g
  count : g.bodies.val.length + g.members.val.length ≤ 33554432
  walk : Admit.Walk.total g = g.members.val.length
  groups : 0 < g.patterns.val.length
  members : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length
  root : ∃ i, l.root = some i ∧ i.val < g.bodies.val.length

theorem Stood.origin (h : Stood l a b) : a.program = l.program ∧ b.root = l.root := by
  obtain ⟨_,run⟩ := h.start
  obtain ⟨one,two⟩ := begun run
  exact ⟨one,(rooted h.run).trans two⟩

theorem Stood.sized (h : Stood l a b) : Sized l b.program := by
  have facts := h.facts
  have same := h.origin.1
  have stable : Access.Placement.Stable l.program b.program := same ▸ facts.stable
  obtain ⟨walk,arms,count⟩ := Schedule.census Expansion.ParserJobs.source_parser_actions h.input stable
  obtain ⟨_,_,_,_,_,_,_,_,_,_,read,root,load,image,edges,_⟩ := h.input
  have entry : ∃ i, l.root = some i := by
    obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := image
    exact ⟨_,eq.trans root⟩
  obtain ⟨i,eq⟩ := entry
  obtain ⟨_,_,_,slot⟩ := image.position read eq
  refine ⟨facts.arena,stable,stable.listed (acquired load),SourceFields.distinct load stable,arms,
    count,walk,?_,?_,i,eq,?_⟩
  · have := edges.groups
    have := facts.patterns.length_le
    rw [same] at this
    omega
  · intro m hit
    rw [stable.members] at hit
    rw [stable.fixed.length]
    exact edges.members m hit
  · rw [stable.fixed.length]
    exact (List.getElem?_eq_some_iff.mp slot).choose

theorem Stamped.sized (h : Stamped l a b d g) : Sized l g := by
  have old := h.toStood.sized
  have stamp := Access.Placement.identity_stamp h.stamped
  have stable := old.stable.trans stamp.stable
  obtain ⟨walk,arms,count⟩ :=
    Schedule.census Expansion.ParserJobs.source_parser_actions h.input stable
  have length := stamp.stable.fixed.length
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨_,_,patterns,_⟩ := slots
  obtain ⟨i,root,low⟩ := old.root
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,load,_⟩ := h.input
  refine ⟨old.arena.identified h.stamped,stable,stable.listed (acquired load),
    SourceFields.distinct load stable,arms,count,walk,?_,?_,i,root,length ▸ low⟩
  · rw [← patterns]
    exact old.groups
  · intro m hit
    rw [stamp.members] at hit
    rw [length]
    exact old.members m hit

/-- Every table address is stored, and the walk has room for its parts. -/
theorem Sized.addressed (h : Sized l g) : Addressed g g.bodies.val.length := by
  have size := h.arena.size
  have platform := RustM3.Driver.platform
  refine ⟨h.groups,fun x hit i mem => ?_,?_,⟨?_,?_,by simp,?_⟩,le_rfl,h.arena.bodies,h.members,
    h.arena.terms,h.arena.rows,h.arena.operands,h.arena.patterns⟩
  · obtain ⟨j,atBody⟩ := List.mem_iff_getElem?.mp hit
    have low := (List.getElem?_eq_some_iff.mp atBody).choose
    have cap := low.trans_le g.bodies.property
    obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    obtain ⟨_,read,_⟩ := h.listed.2 w x atBody i mem
    exact (List.getElem?_eq_some_iff.mp read).choose
  · rw [h.listed.1]
    simp
  · change cells g + 2 * 0 + 2 ≤ Usize.max
    omega
  · intro x hit
    have := SourceFields.declarations h.listed h.once x hit
    have := h.arms x hit
    have := h.count
    omega
  · intro v hit
    have := h.arena.chains v hit
    omega

theorem Stamped.measured (h : Stamped l a b d g) :
    ∃ i, b.root = some i ∧ i.val < g.bodies.val.length ∧
      ∃ n reason, Structural.Layout g .Source n ∧ n.nodes = vertices g ∧
        preflight.source g b.root false = .ok reason ∧
        (reason = none ↔ Structural.Below n (.Body i) 300) := by
  obtain ⟨i,root,low⟩ := h.sized.root
  have here : b.root = some i := h.toStood.origin.2.trans root
  obtain ⟨n,reason,form,all,run,ok,_⟩ := h.sized.addressed.source i low false
  exact ⟨i,here,low,n,reason,form,all,here ▸ run,ok⟩

/-- The second preflight answers on every identified program. -/
theorem measuring : Measuring := by
  intro l a b d g h
  obtain ⟨_,_,_,_,reason,_,_,run,_⟩ := h.measured
  exact ⟨reason,run⟩

/-- An accepted program has a small part graph below its root. -/
theorem Measured.shallow (h : Measured l a b d g) :
    ∃ i n, b.root = some i ∧ i.val < g.bodies.val.length ∧ Structural.Layout g .Source n ∧
      n.nodes = vertices g ∧ Structural.Below n (.Body i) 300 := by
  obtain ⟨i,root,low,n,reason,form,all,run,ok⟩ := h.toStamped.measured
  cases Result.ok_injective (run.symm.trans h.sound)
  exact ⟨i,n,root,low,form,all,ok.mp rfl⟩

end RustM4.Configured.SourceScheduledChecks
