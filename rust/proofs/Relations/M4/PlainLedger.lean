import Relations.M4.HostCost
import Relations.M4.Multiplicity
import Relations.M4.DeclarationOrder

/-! Charges for the host admission of a graph with no algorithm bodies.
Each position inspected, including the final empty stack, spends one
work unit. A first visit to a part with several incoming edges also charges
three storage units. Reusing an existing key costs no storage. The first charge
that cannot be paid determines the reason returned to the host. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph

inductive PendingPart where
  | enter (p : Part)
  | more (p : Part) (j : Usize)

def simple : Part → Prop
  | .Expr _ | .Rows .. => True
  | _ => False

/-- One bit per work charge. A set bit adds a storage charge after it. -/
inductive Charges (d : Network) (root : Part) :
    List Part → List PendingPart → List Bool → Prop where
  | endAt {seen} : Charges d root seen [] [false]
  | reuse {seen p xs bs} : simple p → p ∈ seen → Multiple d root p →
      Charges d root seen xs bs → Charges d root seen (.enter p::xs) (false::bs)
  | visit {seen p xs bs} {b : Bool} : simple p → p ∉ seen →
      (b = true ↔ Multiple d root p) → Charges d root (seen ++ [p]) (.more p 0#usize::xs) bs →
      Charges d root seen (.enter p::xs) (b::bs)
  | close {seen p xs bs} {j : Usize} : (d.children p)[j.val]? = none →
      Charges d root seen xs bs → Charges d root seen (.more p j::xs) (false::bs)
  | next {seen p xs bs e} {j k : Usize} : simple p → (d.children p)[j.val]? = some e →
      k.val = j.val + 1 → Charges d root seen (.enter e.part::.more p k::xs) bs →
      Charges d root seen (.more p j::xs) (false::bs)

def debit (w u : Usize) : Nat → Nat → List Bool → admission.Verdict
  | _,_,[] => .Admitted
  | 0,_,_::_ => .Limit (.Work w)
  | .succ n,k,false::bs => debit w u n k bs
  | .succ n,k,true::bs =>
    if k < 3 then .Limit (.Storage u) else debit w u n (k-3) bs

def forecast (m : Meter) (bs : List Bool) : admission.Verdict :=
  match m.failure with
  | some stop => .Limit stop
  | none => debit m.max_work m.max_storage (m.max_work.val - m.work.val)
      (m.max_storage.val - m.storage.val) bs

def PlainResult (g : graph.Graph) (p : Part) (v : admission.Verdict) : Prop :=
  ∃ d m bs, Admit.Walk.Table g d ∧ p ∈ d.nodes ∧ InitialMeter g m ∧
    Charges d p [] [.enter p] bs ∧ v = forecast m bs

end RustM4.HostRules
