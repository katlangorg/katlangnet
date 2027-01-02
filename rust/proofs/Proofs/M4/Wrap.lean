import Proofs.M4.Marker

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

set_option maxHeartbeats 2900000 in
theorem occurrence {r g m env s owner n budget r' h u final}
    (call : rewrite.Rewrites.occurrence r g m env s (owner,n) budget = .ok (r',h,u,final)) :
    ∃ usage before links head out graph map places target choice,
      signature.System.usage s.system n = .ok usage ∧
      rewrite.Rewrites.lifted_receiver before links s n head = .ok (out,graph,map) ∧
      Chosen env map graph n out usage.marker choice ∧
      Wrap graph map out h places target choice ∧
      overlay.Map.replace places n target = .ok u := by
  rw [rewrite.Rewrites.occurrence] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨usage,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,before,links,head⟩,_,call⟩ := returned call
  obtain ⟨⟨out,graph,map⟩,receiver,call⟩ := returned call
  obtain ⟨⟨after,places,target⟩,decision,call⟩ := returned call
  obtain ⟨_,replace,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  suffices all : ∃ choice, Chosen env map graph n out usage.marker choice ∧
      Wrap graph map out h places target choice by
    obtain ⟨choice,chosen,wrap⟩ := all
    exact ⟨usage,before,links,head,out,graph,map,places,target,choice,read,receiver,
      chosen,wrap,replace⟩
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

end RustM4.Spread
