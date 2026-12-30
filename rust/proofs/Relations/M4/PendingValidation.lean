import Relations.M4.SourceAdmission

/-! A pending source clause prevents construction of a direct host table.
The source wrapper still runs the metered validator on the same graph.
A resource stop here needs both a failed production meter and an independent
charge account. The earlier, ordered source checks remain compulsory. -/

namespace RustM4.Completion

open Aeneas.Std katlang_kernel

/-- Observe the actual returned meter. The optional error from the same
call cannot replace its first resource failure. Both charge accounts are
on the source graph, including the final wrapper. -/
def ValidationFailure (g : graph.Graph) (s : admission.order.Order) (i : graph.Node)
    (why : budget.Stop) : Prop :=
  ∃ policy clock c r m ch h a b t out,
    budget.Policy.standard = .ok policy ∧ budget.Meter.new g policy = .ok clock ∧
    catalog.Catalog.new = .ok c ∧ admission.regions.Regions.new g s clock = .ok (r,m) ∧
    admission.aliases.Chains.new = .ok ch ∧ admission.invariants.Heads.new = .ok h ∧
    walk.Pending.new admission.validation.Task = .ok a ∧
    walk.Pending.push a (.Enter ⟨.Expr i,0#usize,none,0#usize⟩ : admission.validation.Task) = .ok b ∧
    admission.validation.check_loop g s ⟨c,r,ch,h,m,none,b⟩ = .ok (t,out) ∧
    HostRules.InitialMeter g clock ∧ HostRules.Account g m ∧ HostRules.Account g t ∧
    t.failure = some why

/-- The extra source case is confined to pending programs returning a limit.
Check the full layout first, then the absence of an earlier declaration or
duplicate refusal on the selected network. Use that scan for validation. -/
def PendingValidation (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict) : Prop :=
  (∃ body ∈ g.bodies.val, body.pending = true) ∧
  ∃ (i : graph.Node) (x : graph.Expression) (d : Structural.Diagram)
    (r : ParentGraph.Network) (access : Slice host.Access) (s : admission.order.Order)
    (why : budget.Stop),
    i.val + 1 = g.nodes.val.length ∧ g.nodes.val[i.val]? = some x ∧
    x.term = .Block id ∧ x.site = none ∧ g.levels.val = [] ∧
    Structural.Layout g .Evaluation d ∧ .Expr i ∈ d.nodes ∧
    Structural.Below d (.Expr i) 300 ∧ Active g i r ∧ access.val = [] ∧
    Written.Keys.FirstConflict g access r (.Expr i) none ∧
    (∀ xs, ParentGraph.Tour r [] [.Expr i] xs →
      xs.findSome? (Admit.Walk.sameLevel g) = none) ∧
    admission.order.declarations g (.Expr i) = .ok s ∧
    admission.declarations.conflict g access s = .ok none ∧ s.duplicate = none ∧
    admission.validation.check g s (.Expr i) = .ok v ∧
    ValidationFailure g s i why ∧ v = .Limit why

end RustM4.Completion
