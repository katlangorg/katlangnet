import Proofs.M4.SourceSheetSignatureCostTables

/-! The overlay maps each original address to a term with the same
admissible roles. A visited formal becomes a parameter and can then
occupy a value position. No ordering of distinct children is required. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.SourceLocating (Steady associated stamped before)
open Configured.SourceSealing (push_ran)

variable {o : Opening} {a : Settled o} {g h : graph.Graph} {m u : overlay.Map}
  {P : graph.Node → Prop} {n z : graph.Node} {r : signature.Role}

def Formal (a : Settled o) (n : graph.Node) :=
  ∃ k i, Reads o.l.program n k ∧ Points a.f n (.Parameter i)

structure Copies (a : Settled o) (P : graph.Node → Prop) (m : overlay.Map) (g : graph.Graph) :
    Prop where
  graph : Along (size o) o.l.program g
  place : ∀ i : katlang_kernel.graph.Node, ∀ e, o.l.program.nodes.val[i.val]? = some e →
    ∃ p, m.places.val[i.val]? = some p ∧ p.detected = p.rewritten ∧
      (∀ r, Term o.l.program i r → Term g p.rewritten r) ∧
      (P i → Formal a i → ∀ r, Term g p.rewritten r)

theorem Term.existsAt (term : Term g n r) : ∃ e, g.nodes.val[n.val]? = some e := by
  cases term with
  | empty get _ | bool get _ | param get _ | read get _ | call get _ _ _ _ | spread get _ _ =>
    exact ⟨_,(Admit.expr_iff ..).mp get⟩

theorem Copies.output (h : Copies a P m g) (term : Term o.l.program n r)
    (read : overlay.Map.output m n = .ok z) : Term g z r := by
  obtain ⟨_,get⟩ := term.existsAt
  obtain ⟨p,hit,_,keep,_⟩ := h.place _ _ get
  simp [overlay.Map.output,overlay.Map.at,fetch,hit] at read
  rw [←read]
  exact keep _ term

theorem Copies.later (h₁ : Copies a P m g) (grow : Along (size o) g h) (move : Steady m u) :
    Copies a P u h := by
  refine ⟨h₁.graph.trans grow,fun i e get => ?_⟩
  obtain ⟨p,hit,same,keep,done⟩ := h₁.place i e get
  obtain ⟨q,read,eq,at_,_⟩ := move _ _ hit
  exact ⟨q,read,at_.trans (same.trans eq.symm),by rw [eq]; exact fun r t => (keep r t).later grow,
    by rw [eq]; exact fun mem param r => (done mem param r).later grow⟩

private theorem bundledLoop {it xs b c v w} (prior : Copies a P m g) (rest : Rest it xs)
    (terms : ∀ i ∈ xs, ∀ r, Term o.l.program i r)
    (init : ∀ j ∈ v.val, ∀ r, Term g j r)
    (run : overlay.Map.bundle_loop it m b v = .ok (c,w)) :
    ∀ j ∈ w.val, ∀ r, Term g j r := by
  induction xs generalizing it v b with
  | nil =>
    rw [overlay.Map.bundle_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact init
  | cons i xs ih =>
    obtain ⟨_,go,tail⟩ := RustM2.more rest
    rw [overlay.Map.bundle_loop,go,bind_ok] at run
    obtain ⟨z,read,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,add,run⟩ := returned run
    refine ih tail (fun i hit => terms i (List.mem_cons_of_mem _ hit)) ?_ run
    intro j hit r
    rw [push_ran add] at hit
    rcases List.mem_append.mp hit with old|here
    · exact init j old r
    cases List.mem_singleton.mp here
    exact prior.output (terms _ List.mem_cons_self r) read

theorem bundled {i j} (prior : Copies a P m g) (run : overlay.Map.bundle m g i = .ok (j,h)) :
    Along (size o) g h ∧
    ∀ vs, graph.Graph.bundle_items o.l.program i = .ok vs →
      (∀ y ∈ vs.val, ∀ r, Term o.l.program y r) →
      ∃ ws, graph.Graph.bundle_items h j = .ok ws ∧ ∀ y ∈ ws.val, ∀ r, Term h y r := by
  rw [overlay.Map.bundle] at run
  obtain ⟨xs,get,run⟩ := returned run
  obtain ⟨_,iter,run⟩ := returned run
  cases Result.ok_injective iter
  obtain ⟨⟨b,v⟩,loop,run⟩ := returned run
  cases b
  · cases Result.ok_injective run
    exact ⟨.refl _ _,fun vs read terms =>
      ⟨vs,prior.graph.items read,fun y hit r => (terms y hit r).later prior.graph⟩⟩
  obtain ⟨grow,at_⟩ := addRow run (size o)
  refine ⟨grow,fun vs read terms => ⟨_,at_,?_⟩⟩
  cases Result.ok_injective (get.symm.trans (prior.graph.items read))
  have ok := bundledLoop prior (rest_start _) terms (by simp) loop
  exact fun y hit r => (ok y (by simpa using hit) r).later grow

theorem fromTerm {term} (run : overlay.Map.from m g n term = .ok (z,u,h)) (amount : Nat) :
    Along amount g h ∧ Steady m u ∧ ∃ e, graph.Graph.expr h z = .ok e ∧ e.term = term := by
  rw [overlay.Map.from] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,associate,run⟩ := returned run
  obtain ⟨_,stamp,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨⟨⟨[_],(push_ran push).symm⟩,List.prefix_rfl,fun _ _ get =>
    ⟨_,get,rfl,rfl,fun _ h => h⟩⟩,(associated associate).2.2.1.trans (stamped stamp).2,?_⟩
  simp [graph.Graph.expr,fetch,push_ran push]

end RustM4.Sheet.SourceSheetSignatureCost
