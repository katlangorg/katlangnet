import Proofs.M4.AdmissionEntrance
import Proofs.M4.HostLayout

/-! Address premises left after deriving all property handles, host
levels, member destinations and the final wrapper from publication. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Host.Storage

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}

structure Remaining (g : graph.Graph) : Prop where
  room : Space g []
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

/-- The program ends in the block of its root and has no host records. -/
structure Prepared (g : graph.Graph) (id : graph.Instance) (i : graph.Node)
    (acc : Slice host.Access) : Prop where
  last : i.val + 1 = g.nodes.val.length
  node : g.nodes.val[i.val]? = some ⟨.Block id,none,none⟩
  parents : g.levels.val = []
  blank : acc.val = []
  tables : Remaining g → Addressed g g.bodies.val.length

/-- The check of a prepared program returned this verdict. -/
structure Wrapper (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict)
    (i : graph.Node) (acc : Slice host.Access) : Prop extends Prepared g id i acc where
  check : admission.check_program g acc (.Expression i) = .ok (v,g)

theorem entrance {t cap profile ops policy inputs a}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    ∃ id i acc, a.root = some id ∧ a.document.root = some id ∧ Wrapper a.program id v i acc := by
  obtain ⟨layout,id,before,b,root,doc,checked,read,_⟩ := Access.reached_rows call verdict
  obtain ⟨empty,listed⟩ := Access.Placement.published_owners call verdict
  obtain ⟨i,acc,_,last,hit,frame,nil,run⟩ := wrapped checked empty
  refine ⟨id,i,acc,root,doc,⟨last,hit,empty,nil,?_⟩,run⟩
  intro rest
  have body : a.program.bodies.val[id.val]? = some b := by rw [frame]; exact read
  have room := (rest.bodies _ (List.mem_of_getElem? body)).2.2.1
  refine ⟨Nat.zero_lt_of_lt room,?_,by simp [empty],rest.room,le_rfl,rest.bodies,
    layout.members,rest.terms,rest.rows,rest.chains,rest.patterns⟩
  intro x mem key atKey
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨k,rfl⟩ := Lowering.address (lt.trans_le a.program.bodies.property)
  obtain ⟨_,prop,_⟩ := listed k x get key atKey
  exact (List.getElem?_eq_some_iff.mp prop).choose

end RustM4.SourceAdmission
