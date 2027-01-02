import Proofs.M4.SourceClauseArrivalStacks
import Proofs.M4.SourceRecordingBuilder

/-! The work stack pairs each pending close with the return to its parent. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.shapes
variable {debt : Nat} {f : Nat → Nat} {out : graph.Patterns} {xs : List Step} {c d : Composition}

inductive Layers (g : graph.Graph) (out : graph.Patterns) :
    List Step → graph.Patterns → List Nat → Prop
  | base : Layers g out [] out []
  | nest {p l idx source sub par rest O v} : Layers g out rest par O →
      v ∈ g.patterns.val → p ∈ v.val → Patterns.child p = some source →
      Layers g out (.Close p sub par :: .Item l idx par :: rest) sub (sub.val :: O)

theorem Layers.keep (layers : Layers g out xs k O) (kept : Retained g h) :
    Layers h out xs k O := by
  induction layers with
  | base => exact .base
  | nest _ mem hit child ih =>
    obtain ⟨_,new,sub⟩ := kept _ mem
    exact .nest ih new (sub hit) child

theorem Layers.top (layers : Layers g out xs k O) : k.val ∈ out.val :: O := by
  cases layers <;> simp

inductive Ready (g : graph.Graph) (out : graph.Patterns) :
    List Step → List Nat → Prop
  | close {ys m L} : Layers g out ys m L → Ready g out ys L
  | read {ys m L src idx} : Layers g out ys m L → Ready g out (.Item src idx m :: ys) L

def Working (a : graph.Graph) (f : Nat → Nat) (debt : Nat) (c : Composition) (g : graph.Graph) : Prop :=
  ∃ w O xs, Open a f debt c.output g w O ∧ Stack c.work xs ∧ Ready g c.output xs O

set_option maxHeartbeats 1500000 in
theorem item {src idx} (x : Open a f debt c.output g w O) (layers : Layers g c.output xs k O)
    (st : Stack c.work (.Item src idx k :: xs)) (mem : v ∈ g.patterns.val) (hit : p ∈ v.val)
    (call : Composition.item c g s p k = .ok (d,h)) : Working a f debt d h := by
  have nest : ∀ l, Patterns.child p = some l →
      ∀ sub u, graph.Graph.signature g (alloc.vec.Vec.new graph.Pattern) = .ok (sub,u) →
      ∀ pending, walk.Pending.push c.work (.Close p sub k) = .ok pending →
      ∀ todo, walk.Pending.push pending (.Item l 0#usize sub) = .ok todo →
      ∀ groups, Working a f debt {c with groups := groups, work := todo} u := by
    intro l child sub u signed pending push todo push' groups
    obtain ⟨price,y,keep⟩ := x.push signed
    have fst := (prior% SourceRecordingBuilder Configured.SourceRecording.stack_pushed) st push
    have snd := (prior% SourceRecordingBuilder Configured.SourceRecording.stack_pushed) fst push'
    obtain ⟨_,new,sub'⟩ := keep _ mem
    exact ⟨_,_,_,y,snd,.read (.nest (layers.keep keep) new (sub' hit) child)⟩
  unfold Composition.item at call
  cases kind : p.kind <;> rw [kind] at call
  · obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call
      exact ⟨_,_,_,x,st,.read layers⟩
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨b,_,call⟩ := returned call
      obtain ⟨_,put,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨cost,good⟩ := leaf (w := w) (g := g) (O := c.output.val :: O)
        (p := {p with kind := .Bind b}) rfl
      obtain ⟨_,next,keep⟩ := x.put layers.top good (by rw [cost]; exact Nat.add_le_add_right x.paid _)
        (by rw [cost]; exact Nat.add_le_add_right x.spent _) put
      exact ⟨_,_,_,next,st,.read (layers.keep keep)⟩
    cases Result.ok_injective call
    exact ⟨_,_,_,x,st,.read layers⟩
  all_goals
    rw [child_run,bind_ok] at call
    cases child : Patterns.child p with
    | none =>
      rw [child] at call
      cases Result.ok_injective call
      exact ⟨_,_,_,x,st,.read layers⟩
    | some l =>
      rw [child] at call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      simp only [uncurry_apply_pair] at call
      split at call
      · obtain ⟨⟨_,_⟩,signed,call⟩ := returned call
        obtain ⟨_,push,call⟩ := returned call
        obtain ⟨_,push',call⟩ := returned call
        cases Result.ok_injective call
        exact nest _ child _ _ signed _ push _ push' _
      cases Result.ok_injective call
      exact ⟨_,_,_,x,st,.read layers⟩

end RustM4.Configured.SourceClauseArrival.Nesting
