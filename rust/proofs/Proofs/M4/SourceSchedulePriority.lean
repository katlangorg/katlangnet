import Proofs.M4.SourceJoinReads
import Proofs.M4.RepeatedName
import Proofs.M4.Cache
import Proofs.M4.Priority

/-! Only an order reporting a repeated declaration identity needs a
comparison. A conflict or a duplicate discharges the whole call before
the algorithm validator starts. The verifier sees no host parents. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel

def Comparisons (g : graph.Graph) (acc : Slice host.Access) (s : admission.order.Order) :
    Prop :=
  s.repeated = true → ∃ c, admission.declarations.conflict g acc s = .ok c ∧
    ∀ x, c = some x → x.next ∈ s.before.val

def ValidationRun (g : graph.Graph) (i : graph.Node) (acc : Slice host.Access)
    (s : admission.order.Order) : Prop :=
  admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
    ∃ v, admission.validation.check g s (.Expr i) = .ok v

private theorem scanned_blame {g root s} {c : admission.Conflict}
    (scan : admission.order.declarations g root = .ok s)
    (mem : c.next ∈ s.before.val) : ∃ site, Admit.blame g c = some site := by
  obtain ⟨a,atBody,targets⟩ := Clauses.source_join_reads scan c.next mem
  unfold Admit.blame
  split
  · rw [atBody]
    cases kind : a.kind
    case Alias target ref runtime =>
      obtain ⟨e,read⟩ := targets _ _ _ kind
      exact ⟨e.site,by simp [kind,read]⟩
    all_goals exact ⟨none,by simp [kind]⟩
  exact ⟨_,rfl⟩

theorem priority {g : graph.Graph} {i : graph.Node} {acc : Slice host.Access} {s}
    (empty : g.levels.val = []) (ps : Slice graph.Parent) (plain : ps.val = [])
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (duplicate : ∀ m, s.duplicate = some m → ∃ p, g.members.val[m.val]? = some p)
    (compare : Comparisons g acc s) (validate : ValidationRun g i acc s) :
    ∃ v, admission.identified g acc (.Expression i) ps = .ok v := by
  have encoding : Host.Encoding g.levels.val := by simp [Host.Encoding,empty]
  have clean : Host.Clean g := by
    intro p b call
    unfold admission.provenance.invalid at call
    obtain ⟨_,read,_⟩ := returned call
    simp [graph.Graph.level,fetch,empty] at read
  have tokens := Host.verify_clean encoding clean ps (by simp [plain])
  obtain ⟨choice,selected,origin⟩ :
      ∃ c, admission.declarations.conflict g acc s = .ok c ∧
        ∀ x, c = some x → x.next ∈ s.before.val := by
    cases flag : s.repeated
    · exact ⟨none,by simp [admission.declarations.conflict,flag],by simp⟩
    exact compare flag
  cases choice with
  | some c =>
    obtain ⟨_,hit⟩ := scanned_blame scan (c := c) (origin c rfl)
    exact ⟨_,Admit.Checked.run (.declaration tokens scan selected hit)⟩
  | none =>
    cases repeated : s.duplicate with
    | some m =>
      obtain ⟨_,read⟩ := duplicate m repeated
      exact ⟨_,Admit.Checked.run (.duplicate tokens scan selected repeated read)⟩
    | none =>
      obtain ⟨v,run⟩ := validate selected repeated
      exact ⟨v,Admit.Checked.run (.validation tokens scan selected repeated run)⟩

end RustM4.Configured.Schedule
