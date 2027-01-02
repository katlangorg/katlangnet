import Proofs.M4.SourceEntering
import Proofs.M4.SourceCopyGrowth
import Proofs.M4.SourceCopyImages

/-! The two guarantees about expression copies needed when resuming the scopes.
A read keeps its name, and a *recorded* copy is beyond the old table. The
identity fallback for an unrecorded expression would not suffice here. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel materialization.copy Access.Root Clauses Clauses.CopyWalk
open SourceScheduledSettlement (Reads)

/-- Refer to the checked loop invariants in the existing non-module files by their
declaring file and name. The public corollaries of these lemmas forget intermediate
facts needed for the second load. -/
scoped macro "prior% " file:ident decl:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore (`Proofs.M4 ++ file.getId) (`RustM4 ++ decl.getId)))

variable {g h : graph.Graph} {text : Slice materialization.Original}
  {roots : Slice graph.Instance} {c d : Copies}

theorem placed_after (call : Copies.of g text roots = .ok (c,h)) :
    ∀ n m, SourceEntering.Placed c n m → g.nodes.val.length ≤ m.val := by
  delta Copies.of at call
  obtain ⟨_,fresh,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,seed,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,work,call⟩ := returned call
  cases Result.ok_injective call
  delta Copies.new at fresh
  obtain ⟨_,bodies,fresh⟩ := returned fresh
  obtain ⟨_,nodes,fresh⟩ := returned fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  have p := (prior% SourceCopyImages Clauses.SourceCopyImages.drained) g text _ _
    ((prior% SourceCopyImages Clauses.SourceCopyImages.rooted) g _ _ _
      ((prior% SourceCopyImages Clauses.SourceCopyImages.Held.mk) le_rfl le_rfl
        ((prior% SourceCopyImages Clauses.SourceCopyImages.Within.blank) bodies)
        ((prior% SourceCopyImages Clauses.SourceCopyImages.Within.blank) nodes)) _ seed) _ work
  rintro n m ⟨_,_,_,_,_,hit⟩
  exact ((prior% SourceCopyImages Clauses.SourceCopyImages.Held.node) p _
    (List.mem_of_getElem? hit)).1

private theorem read_term {t u : graph.Term} {k : graph.Name}
    (call : Copies.term c g t = .ok (u,h)) (read : u = .Read k) : t = .Read k := by
  subst u
  unfold Copies.term at call
  cases t <;> dsimp only at call
  case Dot =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
  case Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
  case Capture | List =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
  case Call | Select | Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
  case Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
  all_goals cases Result.ok_injective call
  rfl

private def Below (limit : Nat) (g : graph.Graph) : Prop :=
  ∀ e ∈ g.nodes.val, ∀ k, e.term = .Read k → k.val < limit

private theorem Below.leave {limit : Nat} {n} (ok : Below limit g)
    (call : Copies.leave c g n = .ok (d,h)) : Below limit h := by
  unfold Copies.leave at call
  obtain ⟨e,get,call⟩ := returned call
  obtain ⟨⟨_,_⟩,same,call⟩ := returned call
  obtain ⟨_,node,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  intro f mem k read
  simp only [Host.pushedAny node,(prior% SourceCopyGrowth Clauses.SourceCopyGrowth.term) same,
    List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact ok f old k read
  exact ok e (List.mem_of_getElem? ((Admit.expr_iff ..).mp get)) k (read_term same read)

private theorem walked {limit : Nat} (text : Slice materialization.Original) :
    ∀ g c, Below limit g → Returns (fun out => Below limit out.1) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text (motive := fun loop =>
    ∀ g c, Below limit g → Returns (fun out => Below limit out.1) (loop g c))
  · frame_admissible
  intro loop ih g c ok out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some task =>
    cases task <;> obtain ⟨⟨_,_⟩,step,call⟩ := returned call <;> refine ih _ _ ?_ _ call
    case Body =>
      rw [Below,((prior% SourceCopyGrowth Clauses.SourceCopyGrowth.enter) step).1]
      exact ok
    case Close =>
      rw [Below,((prior% SourceCopyGrowth Clauses.SourceCopyGrowth.close) step).1]
      exact ok
    case Visit =>
      rw [Below,((prior% SourceCopyGrowth Clauses.SourceCopyGrowth.visit) step).1]
      exact ok
    case Leave => exact ok.leave step

theorem copied_reads (call : Copies.of g text roots = .ok (c,h)) (same : h.names = g.names)
    (reads : Reads g) : Reads h := by
  unfold Copies.of at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,seed,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  rw [Reads,same]
  refine walked (limit := g.names.words.val.length) text _ _ ?_ _ run
  rw [Below,((prior% SourceCopyGrowth Clauses.SourceCopyGrowth.rooted) _ _ _ _ seed).1]
  exact reads

end RustM4.Configured.SourceClauseArrival
