import Proofs.M4.HostSmallCover

/-! The minimum guarantee uses the same work and storage bounds as
the general theorem. In particular it pays for unsuccessful chases,
and for inspections along every edge, including repeated edges. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}


private theorem sum_bound {ks : List ContextKey} {cost : ContextKey → Nat} {n : Nat}
    (cap : ∀ k ∈ ks, cost k ≤ n) : (ks.map cost).sum ≤ ks.length * n := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have := cap k List.mem_cons_self
    have := ih (fun x mem => cap x (List.mem_cons_of_mem k mem))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem bills (small : Short g) (table : Table g d) (all : xs ⊆ d.nodes) (y : Path) :
    ((keys xs y).map (visitWork g d (names g).length 1)).sum ≤ (keys xs y).length * 129 ∧
    ((keys xs y).map (visitStorage g)).sum ≤ (keys xs y).length * 30 := by
  constructor
  · apply sum_bound
    intro k hit
    have count := names_count small
    have width := degree small (table.read _ (all (keys_parts hit)))
    have fee := Nat.mul_le_mul width (show 2 + (names g).length * 1 ≤ 6 by omega)
    have := locals small k.1
    dsimp only [visitWork]
    omega
  apply sum_bound
  intro k _
  have := locals small k.1
  unfold visitStorage
  omega

theorem fits (small : Short g) (stored : Host.Storage.Stored g)
    (table : Table g d) (here : Admit.start e ∈ d.nodes) :
    FitsContexts g (Admit.start e) := by
  obtain ⟨xs,keep,y,ps,tour,all,short,covers,limited⟩ := cover small stored table here
  obtain ⟨_,nodes,links⟩ := units small
  refine ⟨by omega,by omega,d,xs,keep,names g,keys xs y,ps,1,24,table,here,tour,covers,?_⟩
  have large := RustM2.room
  have count := names_count small
  have pairs := keys_count (xs := xs) y
  have width := edges small table all
  have cost := Nat.mul_le_mul width count
  have blocks := Nat.mul_le_mul short (show (names g).length / 8 + 1 ≤ 1 by omega)
  obtain ⟨work,space⟩ := bills small table all y
  constructor <;> omega

end RustM4.HostRules.Small
