import Proofs.M4.SourceScheduleWords
import Proofs.M4.SourceDirectDecision

/-! Run the host validator on the exact returned declaration order
when all bodies are available. Pending bodies require their own
argument, even if a particular traversal skips all of them. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Host.Storage SourceAdmission SourceBranches RustM3.Projection

theorem validate_direct {g : graph.Graph} {i : graph.Node} (empty : g.levels.val = [])
    (rest : Remaining g) (space : DirectSpace g)
    (direct : ∀ b ∈ g.bodies.val, b.pending = false) : Later g i := by
  intro d r layout _ depth active nodes edges s scan seq _ _
  have small := scan_bound active seq
  have full := space.parts
  obtain ⟨table,here⟩ := direct_table empty direct layout depth active nodes edges seq
    (by omega) space.volume
  have groups : 2 * g.patterns.val.length < Usize.max := by
    have slots := rest.room.slots
    unfold cells at slots
    omega
  obtain ⟨v,result,_⟩ := HostRules.stage (e := .Expression i) table here scan rest.patterns
    (fun a ha => (rest.bodies a ha).2.1) groups space.words
  exact ⟨v,result⟩

def Waiting : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → Eligible a →
    ∀ id, a.root = some id → ∀ ns : alloc.vec.Vec graph.Expression,
      ns.val = a.program.nodes.val ++ [⟨.Block id,none,none⟩] →
        let g := {a.program with nodes := ns}
        Remaining g → DirectSpace g →
        (∃ b ∈ g.bodies.val, b.pending = true) →
          Later g (alloc.vec.Vec.len a.program.nodes)

theorem validators (actions : Expansion.ParserJobs.Actions) (data : Arenas)
    (pending : Waiting) : Validators := by
  intro l input a pass yes id root ns eq g rest _
  have words := validation_words actions input pass yes
  obtain ⟨_,_,parts,volume⟩ := wrapper_space actions data input pass yes root ns eq
  have space : DirectSpace g := ⟨parts,volume,words⟩
  by_cases wait : ∃ b ∈ g.bodies.val, b.pending = true
  · exact pending l input a pass yes id root ns eq rest space wait
  have listed := (prepared input pass yes root ns g rfl rest).1
  apply validate_direct listed.1 rest space
  intro b mem
  cases h : b.pending
  · rfl
  exact (wait ⟨b,mem,h⟩).elim

end RustM4.Configured.Schedule
