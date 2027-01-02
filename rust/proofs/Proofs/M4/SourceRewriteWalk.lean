import Proofs.M4.AdmissionSequence
import Proofs.M4.SourceAliasAvailability
import Proofs.M4.SourceGatheredWalk

/-! The alias definition has to be available, even when the name it
refers to leads elsewhere. The ordered rewrite establishes this at
its output. Stamping and appending the root wrapper preserve it. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children)

/-- Facts still needed before the ordered rewrite. The table comes
from settlement, the graph from detection and signature completion. -/
def BeforeRewrite (l : Loaded) : Prop :=
  ∀ initial f blank first meter scopes solved layers budget fields map det picked selected charged,
    scope.build l.program l.prelude l.root = .ok initial →
    «structure».Facts.empty l.prelude = .ok f →
    overlay.Map.empty = .ok blank → signature.Selection.empty = .ok first →
    «structure».settle l.program initial f l.deferred.layers meter =
      .ok (scopes,solved,layers,budget) →
    overlay.Map.extend blank l.program = .ok fields →
    overlay.Map.detect fields l.program solved scopes = .ok (map,det) →
    signature.complete det scopes solved map first budget = .ok (picked,selected,charged) →
    ∀ (j : graph.Instance) b, picked.bodies.val[j.val]? = some b →
      b.pending = true → b.kind = .Branch ∧
        ∀ y, solved.summary j = .ok y → y.row = none ∧ y.link = .Calculation

private theorem after_stamp {g h : graph.Graph} (stamp : Access.Placement.Stamped g h)
    (earlier : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true) :
    ∀ j t, HostRules.target h j = some t → available h (.Body j) = true := by
  intro j t found
  obtain ⟨b,ref,runtime,read,kind⟩ := target_alias found
  unfold body at read
  have atSlot := congrArg (fun xs : List graph.Algorithm => xs[j.val]?) stamp.fields
  simp only [List.getElem?_map,read,Option.map_some] at atSlot
  obtain ⟨a,prior,same⟩ := Option.map_eq_some_iff.mp atSlot.symm
  have k := congrArg graph.Algorithm.kind same
  have p := congrArg graph.Algorithm.pending same
  change a.kind = b.kind at k
  change a.pending = b.pending at p
  have ok := earlier j t (by simp [HostRules.target,body,prior,k,kind])
  simpa only [available,prior,read,p] using ok

/-- The passes return a graph in which every alias is available. -/
theorem targets_after_passes {l : Loaded} {a : Analysis} (pass : passes l = .ok a)
    (ok : RustM3.Projection.Eligible a) (before : BeforeRewrite l) :
    ∀ j t, HostRules.target a.program j = some t → available a.program (.Body j) = true := by
  obtain ⟨_,_,_,_,_,base,res,_,_,_,_,_,build,init,blank,first,program,_,_,deferred,_,
    env,seed,tables,sel,resolved,trace,_,logs,_,_,_,ident,_⟩ := (Applied.join pass ok).route
  have start : base.selection.finished = false := by rw [sel]; exact Applied.initial_selection first
  have done : res.rewrites.complete = true := by
    rw [logs]
    exact ok.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,settle,extend,detect,finish,write⟩ :=
    Applied.rewrite_route resolved start done trace.clear
  rw [program,env,seed,deferred] at settle
  rw [tables,program] at extend
  rw [program] at detect
  rw [sel] at finish
  have pre := before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ build init blank first
    settle extend detect finish
  have out := source_alias_applied (fun j x h w => (pre j x h w).1)
    (fun j x h w => (pre j x h w).2) write
  exact after_stamp (Access.Placement.identity_stamp ident) out.2

variable {text : Slice U16} {cap : Usize} {profile : reader.Profile}
    {ops : Slice prelude.Operation} {policy : budget.Policy}
    {inputs : Option modules.source.Inputs} {a : Analysis} {v : admission.Verdict}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    (before : ∀ l, katlang_kernel.acquire text a.document profile ops policy inputs = .ok l →
      BeforeRewrite l)

include call verdict before

theorem targets_from_rewrite :
    ∀ j t, HostRules.target a.program j = some t → available a.program (.Body j) = true := by
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,_,_,_,_,_,check⟩ := Access.source_entry call verdict
  obtain ⟨_,shape,_⟩ := Access.admission_gate check
  rw [shape]
  exact targets_after_passes pass ok (before l load)

theorem walk_after_rewrite {id : graph.Instance} {i : graph.Node} {acc : Slice host.Access}
    {d : Diagram} {r : Network}
    (facts : Prepared a.program id i acc) (bounds : Remaining a.program)
    (layout : Layout a.program .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active a.program i (selected a.program r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children a.program true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (checks : ∀ s, admission.order.declarations a.program (.Expr i) = .ok s →
      admission.declarations.conflict a.program acc s = .ok none → s.duplicate = none →
      ∀ keep, Listing s keep →
        ∀ state, SourceMeter.Entered a.program s (.Expr i) keep state →
          Regions.Storage a.program (selected a.program r) (.Expr i) state.regions s.after.val →
          AlgorithmChecks a.program i r s keep state.regions) :
    WalkChecks a.program i acc :=
  walk_with_algorithms facts bounds layout start depth active nodes edges
    (targets_from_rewrite call verdict before) checks

end RustM4.SourceAdmission
