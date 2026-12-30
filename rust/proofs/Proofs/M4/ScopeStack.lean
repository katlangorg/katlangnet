import Proofs.M4.ScopeRowsCost
import Proofs.M4.ScopeWidth

/-! A child cursor needs one spare slot for the pair of its
successor and the next visit. The visit consumes that slot.
Only an unrecorded expression can create a new cursor. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {i : graph.Instance} {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

def bodyCost (g : graph.Graph) (a : graph.Algorithm) : Nat :=
  rowCount g a + a.properties.val.length + rowWidth g a.opens + a.arms.val.length

def outstanding : Jobs → Nat
  | [] => 0
  | .Children .. :: xs => xs.length + 2
  | .Visit .. :: xs | .Enter .. :: xs => xs.length + 1

theorem pending_size (xs : Jobs) :
    xs.length ≤ outstanding xs ∧ outstanding xs ≤ xs.length + 1 := by
  cases xs with
  | nil => simp [outstanding]
  | cons x xs => cases x <;> simp [outstanding]

theorem adopted.bound {rows}
    (placed : adopted g e rows a jobs) (read : g.bodies.val[e.body.val]? = some a)
    (write : Written g e.body rows) : jobs.length ≤ bodyCost g a := by
  unfold adopted at placed
  split at placed
  · rw [placed.1]
    unfold bodyCost
    omega
  obtain ⟨_,targets,rfl⟩ := placed
  simp only [orderTasks,List.length_append,List.length_map,write.count read,targets.length,bodyCost]
  have length := List.length_filterMap_le (f := propertyTask g e.body) (l := a.properties.val)
  omega

def pendingCost (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) :=
  total (feeAt g (bodyCost g)) (charged s p)

def Funded (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (xs : Jobs) : Prop :=
  outstanding xs + total absent s.sites.val ≤ 1 + g.nodes.val.length + pendingCost g p s

theorem Initial.funded {base math} (start : Initial s g p base math) :
    Funded g p s (firstTask p i a) := by
  have := start.census.visits
  unfold Funded
  rw [firstTask,outstanding,List.length_nil]
  omega

theorem Funded.enroll (prior : Funded g p s (.Enter e :: ts))
    (slot : Fresh g s e a l o ts) (put : Enrolled g p s e a l o t jobs) :
    Funded g p t (jobs ++ ts) := by
  obtain ⟨_,_,_,_,_,_,write,placed⟩ := put.placed
  have step := placed.bound slot.body write
  have next : pendingCost g p t = pendingCost g p s + bodyCost g a := by
    have more : charged t p = charged s p ++ [e.body.val] := by simp [charged,put.order]
    simp [pendingCost,more,total,feeAt,slot.body]
  have cap := (pending_size (jobs ++ ts)).2
  rw [List.length_append] at cap
  unfold Funded at prior ⊢
  rw [outstanding] at prior
  rw [put.sites,next]
  omega

theorem Funded.after {x ys} (prior : Funded g p s (x::ts))
    (step : Event g p s ts x t ys) : Funded g p t ys := by
  cases step with
  | openLevel slot _ registered => exact prior.enroll slot registered
  | shared | present | last =>
    have := (pending_size ts).2
    unfold Funded at prior ⊢
    rw [outstanding] at prior
    omega
  | child =>
    unfold Funded at prior ⊢
    rw [outstanding] at prior
    rw [outstanding,List.length_cons]
    omega
  | @occurrence n e l r t next _ vacant _ _ record =>
    have same : pendingCost g p t = pendingCost g p s := by
      simp only [pendingCost,charged,record.order]
    have room := (pending_size (next::ts)).2
    rw [List.length_cons] at room
    have consumed := change_total absent vacant (some r)
    simp only [absent,Option.isNone_none,Option.isNone_some,↓reduceIte,
      Bool.false_eq_true] at consumed
    unfold Funded at prior ⊢
    rw [outstanding] at prior
    rw [record.sites,same]
    omega

theorem Prefix.funded {xs ys} (path : Prefix g p s xs t ys) (start : Funded g p s xs) :
    Funded g p t ys := by
  induction path with
  | refl => exact start
  | next _ step ih => exact ih.after step

end RustM4.Ownership
