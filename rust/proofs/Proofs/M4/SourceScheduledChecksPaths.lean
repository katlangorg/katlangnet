import Proofs.M4.SourceScheduledSettlementState

/-! The paths that the checks after the resolution follow without paying
for them. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel SourceScheduledSettlement

/-- A finite chain of receivers without arguments. -/
inductive Finite (g : graph.Graph) : graph.Node → Prop
  | intro {n : graph.Node} {e : graph.Expression} (read : g.nodes.val[n.val]? = some e)
      (next : ∀ m k x c, e.term = .Dot m k x none c → Finite g m) : Finite g n

/-- The way up from a level. An inline open block goes on in the body that
opens it. -/
def onward (s : scope.Scopes) (l : scope.Level) : Option graph.Instance :=
  match l.ingress with
  | some (.Inline n) =>
    match s.sites.val[n.val]? with
    | some (some r) => some r.owner
    | _ => l.parent
  | _ => l.parent

/-- At most `k` levels lie on that way. -/
inductive Upward (s : scope.Scopes) : Nat → Option graph.Instance → Prop
  | top (k : Nat) : Upward s k none
  | up {k : Nat} {i : graph.Instance} {l : scope.Level} (read : s.levels.val[i.val]? = some l)
      (rest : Upward s k (onward s l)) : Upward s (k+1) (some i)

/-- What a level was entered by is stored. The rows of the root can be
followed. -/
def Seated (p : graph.Graph) (l : scope.Level) : Prop :=
  match l.ingress with
  | some (.Member m) => m.val < p.members.val.length
  | some (.Block n) => n.val < p.nodes.val.length
  | some (.Inline n) => n.val < p.nodes.val.length
  | some .Root => ∀ r ∈ l.written.val, Written p r.value
  | _ => True

end RustM4.Configured.SourceScheduledChecks
