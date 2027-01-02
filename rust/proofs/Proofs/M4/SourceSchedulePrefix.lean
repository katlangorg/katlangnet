import Proofs.M4.SourceScheduleGate
import Proofs.M4.SourceScanZone
import Proofs.M4.SourceSchedulePublish
import Proofs.M4.SourceSequence
import Proofs.M4.AdmissionPrefix
import Proofs.M4.CoherentStorage

/-! Enter validation only after a successful structural check and two
clean declaration checks. The structural refusal branch needs neither
a declaration scan nor a validation run. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural ParentGraph SourceAdmission Completion
  Host.Storage Clauses SourceImage.PropertyOwners

def Later (g : graph.Graph) (i : graph.Node) : Prop :=
  ∀ (d : Diagram) (r : Network), Layout g .Evaluation d → .Expr i ∈ d.nodes →
    Below d (.Expr i) 300 → Active g i (selected g r) → r.nodes = d.nodes →
    (∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)) →
    ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      Admit.Walk.Sequence g (selected g r) (.Expr i) s → ValidationRun g i empty_access s

theorem inspected {g : graph.Graph} {i : graph.Node}
    (listed : Listed g) (once : Distinct g) (ready : Addressed g g.bodies.val.length)
    (last : i.val + 1 = g.nodes.val.length) (rest : Remaining g)
    (bounds : Written.Keys.Room g empty_access) (room : 2 * cells g ≤ Usize.max)
    (validate : Later g i) :
    ∃ v, admission.check_program g empty_access (.Expression i) = .ok (v,g) := by
  obtain ⟨d,r,layout,spec,all,nodes,edges⟩ := ready.describe
  have start : .Expr i ∈ d.nodes := by
    rw [all,within]
    change i.val < g.nodes.val.length
    omega
  by_cases ok : Below d (.Expr i) 300
  case neg =>
    obtain ⟨_,stop,_⟩ := host_refusal (e := .Expression i) layout start ok empty_access
    exact ⟨_,stop⟩
  have here : .Expr i ∈ r.nodes := by rwa [nodes]
  have encoding : Host.Encoding g.levels.val := by simp [Host.Encoding,listed.1]
  obtain ⟨ps,order,run⟩ := public_prefix (e := .Expression i) layout start spec here ok
    encoding empty_access
  have plain : (alloc.vec.Vec.deref ps).val = [] := by
    rw [RustM2.deref_val]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q mem
    have missing := (Host.order_member order mem).inside spec here
    rw [nodes,all,within] at missing
    change q.val < g.levels.val.length at missing
    simp [listed.1] at missing
  obtain ⟨u,same,active,arcs,_⟩ := network spec here
  rw [←same,edges] at arcs
  have eq := same.trans nodes
  obtain ⟨s,scan⟩ := Scan.declarations layout listed.1 (Scan.published listed once) start ok
  have path := scan_order g i listed.1 rest d u layout start eq arcs s scan
  have seq := (scan_tables listed.1 rest layout start ok eq arcs path scan).1
  obtain ⟨v,decision⟩ := on_order listed.1 layout active eq arcs bounds room _ plain scan
    seq (validate d u layout start ok active eq arcs s scan seq)
  exact ⟨v,by rw [run,decision,bind_ok]⟩

end RustM4.Configured.Schedule
