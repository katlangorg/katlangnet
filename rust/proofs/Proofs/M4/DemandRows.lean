import Proofs.M4.Insert

/-! A VALUE use is decided by the sealed table and consumes exactly
that demand and that owner's supply. The resulting node is the input
of receiver adjustment, followed by output spreading and replacement. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

structure Site where
  program : graph.Graph
  overlay : overlay.Map
  log : rewrite.Rewrites
  meter : budget.Meter
  node : graph.Node

/-- The sealed owner and pattern handle determine the key. If the
signature is not uniform, the reference's captured view refines it. -/
structure Checked (s : signature.Selection) (i : graph.Instance) (a : Site)
    (d : Demand) (k : catalog.Key) (b : Bool) (t : budget.Meter) : Prop where
  key : ∃ base uniform, scope.pair i d.patterns = .ok base ∧
    signature.Selection.uniform s d = .ok uniform ∧
    (if uniform then Result.ok base else overlay.Map.view_key a.overlay a.program d.reference base) = .ok k
  paid : budget.Meter.spend a.meter (alloc.vec.Vec.len k.symbols) = .ok (b,t)

inductive PreparedRows (env : scope.Scopes) (s : signature.Selection) (i : graph.Instance) :
    Site → Bool → Option Demand → Option (Demand × graph.Rows) → Site → Prop where
  | none {a b} : PreparedRows env s i a b Option.none Option.none a
  | blocked {a d} : PreparedRows env s i a true (some d) Option.none a
  | stopped {a d k t} : Checked s i a d k false t →
      PreparedRows env s i a false (some d) Option.none {a with meter := t}
  | reused {a : Site} {d k t args} : Checked s i a d k true t →
      catalog.Table.get a.log.arranged k = .ok (some args) →
      PreparedRows env s i a false (some d) (some (d,args)) {a with meter := t}
  | missing {a : Site} {d k t m} : Checked s i a d k true t →
      catalog.Table.get a.log.arranged k = .ok Option.none →
      rewrite.forward.Rewrites.sources a.log a.program env i d t = .ok (Option.none,m) →
      PreparedRows env s i a false (some d) Option.none {a with meter := m}
  | built {a : Site} {d k t b m args r g u table} : Checked s i a d k true t →
      catalog.Table.get a.log.arranged k = .ok Option.none →
      rewrite.forward.Rewrites.sources a.log a.program env i d t = .ok (some b,m) →
      rewrite.Rewrites.share a.log a.program a.overlay b s i d = .ok (args,r,g,u) →
      catalog.Table.insert r.arranged k args = .ok table →
      PreparedRows env s i a false (some d) (some (d,args))
        ⟨g,u,{r with arranged := table},m,a.node⟩

theorem prepare {env i} {s : signature.Selection} {n : graph.Node} {u : signature.Use} {a : Site}
    {choice log g o t} (read : signature.System.usage s.system n = .ok u)
    (h : rewrite.Rewrites.demanded a.log a.program a.overlay env s (i,n) a.meter =
      .ok (choice,log,g,o,t)) :
    PreparedRows env s i a u.blocked u.demand choice ⟨g,o,log,t,a.node⟩ := by
  rw [rewrite.Rewrites.demanded] at h
  simp only [uncurry_apply_pair,read,bind_ok] at h
  cases hd : u.demand with
  | none =>
    rw [hd] at h
    cases Result.ok_injective h
    exact .none
  | some d =>
    rw [hd] at h
    cases hb : u.blocked
    · simp only [hb,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨base,fromOwner,h⟩ := returned h
      obtain ⟨uniform,fixed,h⟩ := returned h
      obtain ⟨k,view,h⟩ := returned h
      obtain ⟨⟨b,w⟩,spent,h⟩ := returned h
      have check : Checked s i a d k b w := ⟨⟨base,uniform,fromOwner,fixed,view⟩,spent⟩
      cases b
      · cases Result.ok_injective h
        exact .stopped check
      obtain ⟨old,find,h⟩ := returned h
      cases old
      · obtain ⟨⟨bundle,m⟩,sources,h⟩ := returned h
        cases bundle
        · cases Result.ok_injective h
          exact .missing check find sources
        obtain ⟨⟨_,_,_,_⟩,built,h⟩ := returned h
        obtain ⟨_,saved,h⟩ := returned h
        cases Result.ok_injective h
        exact .built check find sources built saved
      cases Result.ok_injective h
      exact .reused check find
    rw [hb] at h
    cases Result.ok_injective h
    exact .blocked

inductive Inserted (i : graph.Instance) : Site → Option (Demand × graph.Rows) → Site → Prop where
  | none {a} : Inserted i a Option.none a
  | call {a : Site} {d args call r g u} :
      rewrite.Rewrites.insert_call a.log a.program a.overlay i d a.node args = .ok (call,r,g,u) →
      Inserted i a (some (d,args)) ⟨g,u,r,a.meter,call⟩

end RustM4.Lifting
