import Proofs.M4.SourceRevealed
import Proofs.M4.SourceJoinPasses

/-! The survivor scan uses the arm in the admitted program at its
current address. In the submitted copy the earlier view is still at
its original address. Both scans need a local depth certificate. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural SourceAdmission

def Subtree (g : graph.Graph) (i : graph.Instance) :=
  ∃ d, Layout g .Evaluation d ∧ .Body i ∈ d.nodes ∧ Below d (.Body i) 300 ∧
    Scan.Local g d (.Body i)

namespace Subtree

variable {g : graph.Graph} {i : graph.Instance}

theorem scan (valid : Subtree g i) (empty : g.levels.val = []) :
    ∃ s, admission.order.declarations g (.Body i) = .ok s := by
  obtain ⟨_,plan,here,depth,locality⟩ := valid
  exact Scan.declarations plan empty locality here depth

theorem reveal (valid : Subtree g i) {a} (get : g.bodies.val[i.val]? = some a) :
    Subtree (shown g i a) i := by
  obtain ⟨d,plan,here,depth,locality⟩ := valid
  exact ⟨d,Revealed.layout get plan,here,depth,Revealed.local_slots get locality⟩

theorem branch (valid : Subtree g i) {a} {arm : graph.Arm}
    (read : g.bodies.val[i.val]? = some a) (family : a.kind = .Family)
    (item : arm ∈ a.arms.val) : Subtree g arm.body := by
  obtain ⟨d,plan,here,depth,locality⟩ := valid
  have arc : bare (.Body arm.body) ∈ d.edges (.Body i) := by
    have parts : Children g false (.Body i) (d.edges (.Body i)) := plan.arcs _ here
    generalize d.edges (.Body i) = es at parts ⊢
    cases parts with
    | body get =>
      cases Option.some.inj (read.symm.trans get)
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (by rw [payload,family]; exact List.mem_flatMap.mpr ⟨arm,item,by simp⟩)))
  refine ⟨d,plan,plan.closed _ here _ arc,(depth.drop arc).2.raise (Nat.sub_le ..),?_⟩
  intro j reached
  apply locality
  generalize (preflight.Part.Body j) = target at reached ⊢
  induction reached with
  | here => exact .next .here (List.mem_map_of_mem arc)
  | next _ step ih => exact .next ih step

end Subtree

theorem arm_scan {ready : Analysis} {i : graph.Instance} {l : scope.Level}
    (empty : ready.program.levels.val = [])
    (level : ready.scopes.levels.val[i.val]? = some l)
    (live : ∀ fam index, l.ingress = some (.Arm fam index) →
      ∃ a, ready.program.bodies.val[fam.val]? = some a ∧ a.kind = .Family ∧
        Subtree ready.program fam) : ArmScan ready i := by
  refine ⟨l,level,?_⟩
  cases ingress : l.ingress with
  | none => exact trivial
  | some site =>
    cases site with
    | Arm fam index =>
      obtain ⟨a,get,kind,scope⟩ := live fam index ingress
      exact ⟨a,get,fun _ hit => (scope.branch get kind (List.mem_of_getElem? hit)).scan empty⟩
    | _ => exact trivial

end RustM4.Clauses
