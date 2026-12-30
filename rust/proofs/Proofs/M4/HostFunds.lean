import Proofs.M4.HostAllowanceSubmit
import Proofs.M4.HostChaseCost
import Proofs.M4.HostProbeCost

/-! Separate three balances in the validation loop. Each job pays for
its own inspection, each unused key pays for the children and local
checks at one visit, and the alias pool follows actual chase steps. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

structure Plan (g : graph.Graph) (d : Network) (root : Part) (s : admission.order.Order)
    (keep : graph.Instance → Bool) (R : Regions.Store) (names : List graph.Name)
    (keys : List ContextKey) (places : List Place) (height steps : Nat) : Prop where
  world : World g d root s keep R g.names.words.val.length
  cover : Covers g d root keep names keys places height steps
  width : Regions.Width R names.length
  tour : ∃ xs, Tour d [] [root] xs

theorem Pool.intact {c : Chains} {m : Meter}
    (funds : Pool places height steps work storage c m) : Room m work storage := by
  obtain ⟨_,_,reserve⟩ := funds
  exact reserve.intact

theorem Pool.smaller {c : Chains} {m : Meter} {a b : Nat}
    (funds : Pool places height steps work storage c m) (time : a ≤ work) (space : b ≤ storage) :
    Pool places height steps a b c m := by
  obtain ⟨rest,pending,room⟩ := funds
  exact ⟨rest,pending,Room.smaller room (Nat.add_le_add_left time _) (Nat.add_le_add_left space _)⟩

theorem Pool.debit {c c' : Chains} {m m' : Meter} {a b x y : Nat}
    (funds : Pool places height steps work storage c m)
    (grow : Grows c c') (price : Pays m m' a b)
    (time : a + x ≤ work) (space : b + y ≤ storage) :
    Pool places height steps x y c' m' :=
  (funds.smaller time space).move grow price

def PendingCost (g : graph.Graph) (d : Network) (width height : Nat)
    (spare : List ContextKey) := (spare.map (visitWork g d width height)).sum

def PendingSpace (g : graph.Graph) (spare : List ContextKey) :=
  (spare.map (visitStorage g)).sum

def schedule (d : Network) (scan : Nat) (q : Part) :=
  1 + (d.children q).length * (2 + scan)

theorem split_key {before after : List ContextKey} (p : Path) (g : graph.Graph) (d : Network)
    (q : Part) (n height : Nat) :
    PendingCost g d n height (before ++ (q,p) :: after) =
      PendingCost g d n height (before ++ after) + schedule d (n * height) q +
        armWork g q + parentWork g q ∧
    PendingSpace g (before ++ (q,p) :: after) =
      PendingSpace g (before ++ after) + 6 + 3 * parentWork g q := by
  simp only [PendingCost,PendingSpace,List.map_append,List.map_cons,List.sum_append,
    List.sum_cons,visitWork,visitStorage,schedule]
  omega

end RustM4.HostRules.Allowance
