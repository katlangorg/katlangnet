import Proofs.M4.SourceScheduleVolume
import Proofs.M4.SourceScheduleBlock

/-! Address arithmetic before pushing the wrapper. The first meter
accounts for member and body counts, not for fresh rows or nodes.
The latter must be bounded on the actual rewritten graph. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Host.Storage Clauses SourceAdmission
  SourceImage.PropertyOwners Written.Keys

/-- Only records that can be changed or added by rewriting. -/
structure Arena (g : graph.Graph) : Prop where
  size : 2 * cells g + 4 ≤ Usize.max
  lists : ∀ ps ∈ g.patterns.val, 2 * ps.val.length ≤ Usize.max
  chains : ∀ ls ∈ g.links.val, 2 + 2 * ls.val.length ≤ Usize.max
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  operands : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

variable {g : graph.Graph} {id : graph.Instance} {ns : alloc.vec.Vec graph.Expression}

private theorem code_cost (ms : List graph.Member) :
    (ms.map (entryCost empty_access)).sum = 7 * ms.length := by
  have item (m : graph.Member) : entryCost empty_access m = 7 := by
    have empty : empty_access.val = [] := rfl
    simp [entryCost,empty,metadata]
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons,List.sum_cons,item,ih,List.length_cons]
    omega

private theorem addresses (a : graph.Algorithm) (fields : Host.Bounds.Body g g.bodies.val.length a)
    (le : g.nodes.val.length ≤ ns.val.length) :
    Host.Bounds.Body {g with nodes := ns} g.bodies.val.length a := by
  refine ⟨fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1,?_,fields.2.2.2.2.2⟩
  have target := fields.2.2.2.2.1
  cases h : a.kind <;> simp only [h] at target ⊢
  exact Nat.lt_of_lt_of_le target le

private theorem shifted {t : graph.Term} (entry : TermAddress g g.bodies.val.length t)
    (le : g.nodes.val.length ≤ ns.val.length) :
    TermAddress {g with nodes := ns} g.bodies.val.length t := by
  cases entry with
  | hole => exact .hole
  | grace ok => exact .grace (Nat.lt_of_lt_of_le ok le)
  | ordinary ok =>
    apply TermAddress.ordinary
    cases t <;> simp only [Host.Bounds.Term] at ok ⊢
    all_goals
      first
      | exact ok
      | omega
      | exact ⟨by omega,ok.2.1,by omega,ok.2.2.2⟩

theorem Arena.wrap (safe : Arena g) (listed : Listed g) (once : Distinct g)
    (arms : SourceFields.Short g) (limit : g.bodies.val.length + g.members.val.length ≤ 33554432)
    (inside : id.val < g.bodies.val.length)
    (nodes : ns.val = g.nodes.val ++ [⟨.Block id,none,none⟩]) :
    let h := {g with nodes := ns}
    Remaining h ∧ Written.Keys.Room h empty_access ∧ 2 * cells h + 2 ≤ Usize.max := by
  let h := {g with nodes := ns}
  have length : ns.val.length = g.nodes.val.length + 1 := by simp [nodes]
  have le : g.nodes.val.length ≤ ns.val.length := by omega
  have bound : 2 * cells h + 2 ≤ Usize.max := by
    have room := safe.size
    simp only [h,cells,length] at room ⊢
    omega
  have platform := RustM3.Driver.platform
  refine ⟨⟨⟨?_,?_,by simp,?_⟩,fun a mem => addresses a (safe.bodies a mem) le,
    ?_,fun r mem i here => Nat.lt_of_lt_of_le (safe.rows r mem i here) le,
    fun v mem x here => Nat.lt_of_lt_of_le (safe.operands v mem x here) le,
    safe.patterns⟩,⟨?_,?_,safe.lists,safe.chains⟩,bound⟩
  · change cells h + 2 * 0 + 2 ≤ Usize.max
    omega
  · intro a hit
    have properties := SourceFields.declarations listed once a hit
    have := arms a hit
    omega
  · intro v hit
    have := safe.chains v hit
    omega
  · intro e hit
    change e ∈ ns.val at hit
    rw [nodes,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact shifted (safe.terms e seen) le
    exact .ordinary inside
  · intro b mem
    have := SourceFields.declarations listed once b mem
    rw [code_cost]
    omega
  intro b mem
  have := arms b mem
  omega

end RustM4.Configured.Schedule
