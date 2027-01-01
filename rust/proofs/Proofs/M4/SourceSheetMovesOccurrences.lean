import Proofs.M4.SourceSheetMovesOrigins

/-! The rewrite of a first-order occurrence. A direct callee in the
inferred root can carry a known signature. That is not by itself
a forwarding request. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open signature (Selection)
open rewrite (Rewrites)

variable {s : scope.Scopes} {sel : Selection} {w w' : Rewrites} {id : graph.Instance}
  {meter clock : budget.Meter} {l : scope.Level} {x : graph.Algorithm}

structure Ordinary (sel : Selection) (n : graph.Node) (x : graph.Algorithm) : Prop where
  use : ∀ a, signature.System.usage sel.system n = .ok a →
    a.miss_guard = none ∧ (a.demand = none ∨ a.blocked = true) ∧ a.marker = none ∧
      ∀ p, a.callee = some p → x.kind = .Inferred ∧
        ∀ info, signature.System.signature sel.system p = .ok info →
          ∀ why, info ≠ .Family why

private theorem forwarding {a out}
    (own : g.bodies.val[id.val]? = some x) (use : signature.System.usage sel.system n = .ok a)
    (mode : Ordinary sel n x)
    (run : rewrite.forward.Rewrites.forward w g m s sel (id,n) meter = .ok out) :
    out = (n,w,g,m,meter) := by
  rw [rewrite.forward.Rewrites.forward] at run
  simp only [uncurry_apply_pair,use,bind_ok] at run
  cases eq : a.callee with
  | none => rw [eq] at run; exact (Result.ok_injective run).symm
  | some p =>
    obtain ⟨infer,known⟩ := (mode.use _ use).2.2.2 _ eq
    simp only [eq,signature.equations.closed,(Admit.body_iff ..).mpr own,infer,bind_ok,
      uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨info,get,run⟩ := returned run
    cases info <;> try exact (known _ get _ rfl).elim
    all_goals exact (Result.ok_injective run).symm

private theorem receiver {out : graph.Node} (st : Stored b g m) (plain : Simple b n) :
    rewrite.Rewrites.lifted_receiver g u sel n out = .ok (out,g,u) := by
  unfold rewrite.Rewrites.lifted_receiver
  cases plain with
  | flat get flat =>
    rw [(Admit.expr_iff ..).mpr (st.under.read get),bind_ok]
    rename_i x
    generalize x.term = t at flat ⊢
    cases flat <;> rfl
  | call get form | spread get form | param get form =>
    rw [(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form]

set_option maxHeartbeats 850000 in
private theorem ordinary_step (own : g.bodies.val[id.val]? = some x)
    (mode : Ordinary sel n x) (st : Stored b g m) (plain : Simple b n)
    (run : rewrite.Rewrites.occurrence w g m s sel (id,n) meter = .ok (w',h,u,clock)) :
    w = w' ∧ meter = clock ∧ ∃ j v, overlay.Map.children m g n = .ok (j,v,h) ∧
      Built b g m n j v h ∧ Change b m g n j u h ∧ Origins v u := by
  rw [rewrite.Rewrites.occurrence] at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨a,use,run⟩ := returned run
  obtain ⟨miss,demand,marker,_⟩ := mode.use _ use
  simp only [miss,bind_ok,uncurry_apply_pair] at run
  obtain ⟨out,step,run⟩ := returned run
  rw [forwarding own use mode step] at run
  simp only [uncurry_apply_pair,↓reduceIte] at run
  obtain ⟨_,build,run⟩ := returned run
  obtain ⟨⟨j,v,z⟩,children_,build⟩ := returned build
  cases Result.ok_injective build
  have built := children st plain children_
  have demand_ : rewrite.Rewrites.demanded w z v s sel (id,n) meter =
      .ok (none,w,z,v,meter) := by
    simp only [rewrite.Rewrites.demanded,uncurry_apply_pair,use,bind_ok]
    rcases demand with nil | block
    · rw [nil]
    rw [block]
    cases a.demand <;> rfl
  have st' := st.later built.growth built.places
  simp only [uncurry_apply_pair,bind_ok,Bool.false_eq_true,↓reduceIte,demand_,
    receiver (sel := sel) (u := v) st' plain,marker] at run
  obtain ⟨y,put,run⟩ := returned run
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (show w = w' ∧ z = h ∧ y = u ∧ meter = clock from by
    simpa only [Prod.mk.injEq] using Result.ok_injective run)
  obtain ⟨p,hit,write⟩ := replaced_entry put
  refine ⟨rfl,rfl,j,v,children_,built,changed st built hit write rfl rfl,?_⟩
  intro i x read
  by_cases eq : n.val = i
  · subst i
    cases Option.some.inj (read.symm.trans hit)
    rw [write,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    exact ⟨_,rfl,rfl⟩
  exact ⟨_,by rw [write,List.getElem?_set_ne eq]; exact read,rfl⟩

def Children : Test := fun m g n j u h => overlay.Map.children m g n = .ok (j,u,h)

set_option maxHeartbeats 850000 in
theorem rewrite_scan {vs : alloc.vec.Vec graph.Node}
    (uses : ∀ n ∈ vs.val, Simple b n ∧ Ordinary sel n x) :
    ∀ (k : Nat) (i : Usize) m g, i.val = k → k ≤ vs.val.length → Stored b g m →
      g.bodies.val[id.val]? = some x → meter.failure = none →
      rewrite.Rewrites.body_loop1 w g m s sel.finished sel.system.units sel.system.equations
        sel.system.earlier sel.system.uses sel.system.signatures sel.system.conflicts
        sel.system.order sel.system.rows sel.plans sel.forms sel.bundles sel.gates sel.cycles
        sel.answers sel.refusals sel.ranges sel.rounds sel.classifications sel.interrupted id
        meter vs i = .ok (w',h,u,clock) →
      Scan Children b (vs.val.take k) m g u h ∧ w = w' ∧ meter = clock := by
  intro k
  induction k with
  | zero =>
    intro i m g low _ st _ _ run
    rw [rewrite.Rewrites.body_loop1,ite_eq_right (by scalar_tac)] at run
    simp only [Result.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl,rfl⟩ := run
    exact ⟨Scan.nil _ st,rfl,rfl⟩
  | succ k ih =>
    intro i m g size le st own clean run
    rw [rewrite.Rewrites.body_loop1,ite_eq_left (by scalar_tac)] at run
    have sub : (core.num.Usize.saturating_sub i 1#usize).val = k := by simp [RustM3.sub_val,size]
    have read := List.getElem?_eq_getElem (show k < vs.val.length by omega)
    simp only [clean,core.option.Option.is_none,Option.isNone_none,↓reduceIte,
      lift,bind_ok,fetch,deref_val,sub,read] at run
    obtain ⟨⟨mid,d,v,t⟩,step,run⟩ := returned run
    obtain ⟨plain,mode⟩ := uses _ (List.mem_of_getElem? read)
    obtain ⟨rfl,rfl,j,y,call,built,next,orig⟩ := ordinary_step (sel := sel) own mode st plain step
    simp only [uncurry_apply_pair,clean,core.option.Option.is_some,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨rest,written,after⟩ := ih _ v d sub (by omega) next.stored
      (by rw [built.bodies]; exact own) clean run
    rw [List.take_add_one,read]
    exact ⟨Scan.snoc (kids_low plain) call built next orig rest,written,after⟩

end RustM4.Sheet.SourceSheetMoves
