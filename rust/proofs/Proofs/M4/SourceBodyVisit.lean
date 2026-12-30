import Proofs.M4.SourceWrapperHeight

/-! A clean wrapper walk reduces to a visit of the available root
algorithm. A pending root uses the physical child step and requires
no visit theorem on the selected network. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children)

/-- The remaining walk for a nonpending algorithm below the wrapper.
Use the actual return of the loop, including its clean final meter.
The caller supplies sound catalog entries for this height only. -/
def BodyVisit (g : graph.Graph) (id : graph.Instance) (i : graph.Node)
    (r : Network) (s : admission.order.Order) (keep : graph.Instance → Bool)
    (R : Regions.Store) : Prop :=
  ∀ a, g.bodies.val[id.val]? = some a → a.pending = false →
    Reached (selected g r) (.Expr i) (.Body id) →
    Seen g keep (.Expr i) ⟨.Body id,[],none⟩ →
    ∀ h, h + 2 ≤ Usize.max → Tall (Kid (selected g r)) h (.Body id) →
    ∀ y t out, Live g keep R y → Sound g (selected g r) R keep h y →
      Stack y.todo [.Enter ⟨.Body id,0#usize,none,0#usize⟩,.More ⟨.Expr i,0#usize,none,1#usize⟩] →
      admission.validation.check_loop g s y = .ok (t,out) → t.failure = none →
      (∃ bad, out = some bad ∧ Fails g keep ⟨.Body id,[],none⟩ bad) ∨
      ∃ w, Calm g (selected g r) s keep R y w [.More ⟨.Expr i,0#usize,none,1#usize⟩] ∧
        Passes g keep ⟨.Body id,[],none⟩

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

theorem wrapper_walk {s : admission.order.Order} {keep : graph.Instance → Bool}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    {state : Validation} {t out} (entry : SourceMeter.Entered g s (.Expr i) keep state)
    (loop : admission.validation.check_loop g s state = .ok (t,out)) (ok : t.failure = none)
    (reg : Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val)
    (needs : ∀ a, Regions.Free state.regions (.Expr i) a ↔
      Regions.External g (selected g r) a (.Expr i))
    (visit : BodyVisit g id i r s keep state.regions) :
    Judges g keep [⟨.Expr i,[],none⟩] (out.getD .Admitted) := by
  obtain ⟨z,run,live,stack,_,_,_,firstVisit⟩ :=
    wrapper_catalog facts bounds layout start depth active nodes edges scan marks entry loop ok reg needs
  obtain ⟨y,child,ready,tasks,_,_,same⟩ := wrapper_next facts live stack run ok
  apply facts.judge
  have passed {w} (more : Calm g (selected g r) s keep state.regions y w
      [.More ⟨.Expr i,0#usize,none,1#usize⟩]) (pass : Passes g keep ⟨.Body id,[],none⟩) :
      Judges g keep [⟨.Body id,[],none⟩] (out.getD .Admitted) := by
    have done := wrapper_done facts more.live more.stack (more.run.symm.trans child) ok
    rw [done]
    exact pass.judges [] .Admitted .done
  obtain ⟨a,read⟩ := wrapper_body facts layout start
  cases wait : a.pending with
  | true =>
    obtain ⟨pass,_,more,_⟩ := pending_child facts bounds layout start depth active nodes edges
      scan read wait reg ready tasks child ok
    exact passed more (pass [] none)
  | false =>
    have seq := source_sequence facts bounds layout start depth active nodes edges scan
    obtain ⟨hit,h,room,tall,no⟩ := wrapper_height facts layout active nodes seq read wait
    have sound : Sound g (selected g r) state.regions keep h y := by
      intro q k mem small
      rw [same] at mem
      exact (no (firstVisit q k mem ▸ small)).elim
    have seen : Seen g keep (.Expr i) ⟨.Body id,[],none⟩ :=
      .under .root (.expr facts.child) List.mem_cons_self
    rcases visit a read wait hit seen h room tall y t out ready sound tasks child ok with
      ⟨bad,rfl,fail⟩|⟨w,more,pass⟩
    · exact fail []
    exact passed more pass

/-- The wrapper visit is discharged once the available body walk is
known. The final meter still has to be clean. The prefix of a visit
may itself affect the catalog, so recover the precise entry from the
original run rather than assuming an arbitrary saved entry is fresh. -/
theorem walk_from_body
    (rows : ∀ s, admission.order.declarations g (.Expr i) = .ok s → RegionCollectors g r i s)
    (bodies : ∀ s, admission.order.declarations g (.Expr i) = .ok s →
      admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
      ∀ keep, Listing s keep →
        ∀ state, SourceMeter.Entered g s (.Expr i) keep state →
          Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val →
          (∀ q, Reached (selected g r) (.Expr i) q → ∀ a,
            Regions.Free state.regions q a ↔ Regions.External g (selected g r) a q) →
          BodyVisit g id i r s keep state.regions) :
    WalkChecks g i acc := by
  apply walk_after_wrapper facts bounds layout start depth active nodes edges rows
  intro s scan distinct clear keep marks state t out entry loop ok _ reg needs
  have body := bodies s scan distinct clear keep marks state entry reg needs
  intro _ _ _ _ _ _ _
  exact wrapper_walk facts bounds layout start depth active nodes edges scan marks entry loop ok
    reg (needs _ .here) body

end RustM4.SourceAdmission
