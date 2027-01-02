import Proofs.M4.Marker
import Proofs.M4.DemandRows

/-! Recover the exact spread decision in every returned occurrence,
including an absent site, a synthetic node, a Grace marker and a
non-spreading parent. No conclusion here relies on evaluating the
resulting call. -/

namespace RustM4.Spread

open Aeneas.Std katlang_kernel

def Wrap (g : graph.Graph) (m : overlay.Map) (n : graph.Node)
    (h : graph.Graph) (u : overlay.Map) (k : graph.Node) : Option graph.Member → Prop
  | none => h = g ∧ u = m ∧ k = n
  | some member => overlay.Map.spread m g n member = .ok (k,u,h)

open Lifting (Site PreparedRows)

/-- The input of a demand is fixed by the original occurrence, including
the decision on a missing receiver and the route of its rebuilt node. -/
def Entered (r : rewrite.Rewrites) (g : graph.Graph) (m : overlay.Map)
    (env : scope.Scopes) (s : signature.Selection) (i : graph.Instance) (n : graph.Node)
    (start : budget.Meter) (usage : signature.Use) (a : Site) : Prop :=
  ∃ guard certain out arena map next,
    (match usage.miss_guard with
    | none => guard = m ∧ certain = false
    | some k =>
      (signature.Selection.value s (.Guarded k) = .ok false ∧ guard = m ∧ certain = false) ∨
      (signature.Selection.value s (.Guarded k) = .ok true ∧
        overlay.Map.confirm m n = .ok guard ∧ certain = usage.decisive)) ∧
    rewrite.forward.Rewrites.forward r g guard env s (i,n) start = .ok (out,a.log,arena,map,a.meter) ∧
    (if out = n then overlay.Map.children map arena n = .ok (a.node,next,a.program)
     else a.program = arena ∧ next = map ∧ a.node = out) ∧
    (if certain then ∃ place, overlay.Map.at next a.node = .ok place ∧
      overlay.Map.stamp next a.node
        (match place.route with
        | .Intrinsic _ kind => .Intrinsic .Always kind
        | .Extension _ => .Extension .Always
        | other => other) place.fallback = .ok a.overlay
     else a.overlay = next)

set_option maxHeartbeats 3200000 in
/-- The storage charge comes after receiver adjustment, output spreading
and replacement. These are the sites returned by preparation and insertion
on this occurrence, before changing any meter for an existential witness. -/
theorem occurrence_steps {r g m env s owner n budget r' h u final}
    (call : rewrite.Rewrites.occurrence r g m env s (owner,n) budget = .ok (r',h,u,final)) :
    ∃ (usage : signature.Use) (a b c : Site), ∃ items out graph map places target choice before after flag,
      signature.System.usage s.system n = .ok usage ∧
      Entered r g m env s owner n budget usage a ∧
      rewrite.Rewrites.demanded a.log a.program a.overlay env s (owner,n) a.meter =
        .ok (items,b.log,b.program,b.overlay,b.meter) ∧
      PreparedRows env s owner a usage.blocked usage.demand items b ∧
      Lifting.Inserted owner b items c ∧ c.log = r' ∧ c.meter = b.meter ∧
      rewrite.Rewrites.lifted_receiver c.program c.overlay s n c.node = .ok (out,graph,map) ∧
      Chosen env map graph n out usage.marker choice ∧
      Wrap graph map out h places target choice ∧
      overlay.Map.replace places n target = .ok u ∧
      rewrite.records g = .ok before ∧ rewrite.records h = .ok after ∧
      katlang_kernel.budget.Meter.allocate c.meter (core.num.Usize.saturating_sub after before) = .ok (flag,final) := by
  rw [rewrite.Rewrites.occurrence] at call
  obtain ⟨prior,initial,call⟩ := returned call
  obtain ⟨usage,read,call⟩ := returned call
  obtain ⟨⟨guard,certain⟩,confirm,call⟩ := returned call
  obtain ⟨⟨k,r1,g1,m1,meter⟩,forward,call⟩ := returned call
  obtain ⟨⟨g2,m2,out1⟩,children,call⟩ := returned call
  obtain ⟨m4,stamp,call⟩ := returned call
  obtain ⟨⟨items,r2,g3,m5,t⟩,demand,call⟩ := returned call
  obtain ⟨⟨_,before,links,head⟩,insert,call⟩ := returned call
  obtain ⟨⟨out,graph,map⟩,receiver,call⟩ := returned call
  obtain ⟨⟨after,places,target⟩,decision,call⟩ := returned call
  obtain ⟨_,replace,call⟩ := returned call
  obtain ⟨last,count,call⟩ := returned call
  obtain ⟨_,diff,call⟩ := returned call
  cases Result.ok_injective diff
  obtain ⟨⟨flag,_⟩,charge,call⟩ := returned call
  cases Result.ok_injective call
  let a : Site := ⟨g2,m4,r1,meter,out1⟩
  let b : Site := ⟨g3,m5,r2,t,out1⟩
  let c : Site := ⟨before,links,r',t,head⟩
  have entered : Entered r g m env s owner n budget usage a := by
    refine ⟨guard,certain,k,g1,m1,m2,?_,forward,?_,?_⟩
    · cases miss : usage.miss_guard with
      | none =>
        rw [miss] at confirm
        cases Result.ok_injective confirm
        exact ⟨rfl,rfl⟩
      | some x =>
        rw [miss] at confirm
        obtain ⟨yes,pick,confirm⟩ := returned confirm
        cases yes
        · cases Result.ok_injective confirm
          exact .inl ⟨pick,rfl,rfl⟩
        obtain ⟨_,mark,confirm⟩ := returned confirm
        cases Result.ok_injective confirm
        exact .inr ⟨pick,mark,rfl⟩
    · by_cases eq : k = n
      · simp only [eq,↓reduceIte] at children ⊢
        obtain ⟨⟨_,_,_⟩,step,children⟩ := returned children
        cases Result.ok_injective children
        exact step
      simp only [eq,↓reduceIte] at children ⊢
      cases Result.ok_injective children
      exact ⟨rfl,rfl,rfl⟩
    · cases certain
      · cases Result.ok_injective stamp
        rfl
      obtain ⟨place,found,stamp⟩ := returned stamp
      obtain ⟨route,which,stamp⟩ := returned stamp
      refine ⟨place,found,?_⟩
      dsimp only [a]
      cases hr : place.route with
      | Intrinsic miss k =>
        cases miss <;> simp [hr] at which <;> subst route <;> exact stamp
      | _ =>
        simp only [hr] at which
        cases Result.ok_injective which
        exact stamp
  have added : Lifting.Inserted owner b items c := by
    cases items with
    | none =>
      cases Result.ok_injective insert
      exact .none
    | some pair =>
      cases pair
      obtain ⟨⟨_,_,_,_⟩,built,insert⟩ := returned insert
      cases Result.ok_injective insert
      exact .call built
  suffices all : ∃ choice, Chosen env map graph n out usage.marker choice ∧
      Wrap graph map out h places target choice by
    obtain ⟨choice,chosen,wrap⟩ := all
    exact ⟨usage,a,b,c,items,out,graph,map,places,target,choice,prior,last,flag,read,entered,
      demand,Lifting.prepare (a := a) (s := s) read demand,added,rfl,rfl,
      receiver,chosen,wrap,replace,initial,count,charge⟩
  cases mark : usage.marker with
  | none =>
    rw [mark] at decision
    cases Result.ok_injective decision
    exact ⟨none,.plain rfl,by simp [Wrap]⟩
  | some member =>
    rw [mark] at decision
    obtain ⟨yes,check,decision⟩ := returned decision
    have call' := marked check
    cases yes
    · cases Result.ok_injective decision
      exact ⟨none,.read call',by simp [Wrap]⟩
    simp only [ite_true] at decision
    obtain ⟨source,origin,decision⟩ := returned decision
    have here := writtenAt origin
    cases source with
    | none =>
      cases Result.ok_injective decision
      exact ⟨none,.made here,by simp [Wrap]⟩
    | some raw =>
      obtain ⟨whereAt,positioned,decision⟩ := returned decision
      refine ⟨_,.slot call' here (placed positioned),?_⟩
      cases whereAt with
      | none =>
        obtain ⟨allowed,flag,decision⟩ := returned decision
        cases Result.ok_injective flag
        cases Result.ok_injective decision
        simp [Wrap]
      | some found =>
        obtain ⟨allowed,flag,decision⟩ := returned decision
        have meaning : admits found = allowed := by
          cases h : found <;> simp [h] at flag <;> simp [admits,flag]
        simp only [Option.any_some,meaning]
        cases allowed
        · cases Result.ok_injective decision
          simp [Wrap]
        obtain ⟨⟨_,_,_⟩,change,decision⟩ := returned decision
        cases Result.ok_injective decision
        simpa [Wrap] using change

theorem occurrence {r g m env s owner n budget r' h u final}
    (call : rewrite.Rewrites.occurrence r g m env s (owner,n) budget = .ok (r',h,u,final)) :
    ∃ usage before links head out graph map places target choice,
      signature.System.usage s.system n = .ok usage ∧
      rewrite.Rewrites.lifted_receiver before links s n head = .ok (out,graph,map) ∧
      Chosen env map graph n out usage.marker choice ∧
      Wrap graph map out h places target choice ∧
      overlay.Map.replace places n target = .ok u := by
  obtain ⟨usage,_,_,c,_,out,graph,map,places,target,choice,_,_,_,read,_,_,_,_,_,_,
    receiver,chosen,wrap,replace,_⟩ := occurrence_steps call
  exact ⟨usage,c.program,c.overlay,c.node,out,graph,map,places,target,choice,read,receiver,
    chosen,wrap,replace⟩

end RustM4.Spread
