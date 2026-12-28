import Relations.M4.Guards
import Proofs.M4.RoleAt

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {s : signature.System} {g : graph.Graph} {n : graph.Node} {refs : References}
variable {r : Reference} {e : graph.Expression}

theorem key_read {i : graph.Instance} {sig}
    (read : s.signatures.val[i.val]? = some sig) :
    signature.System.key s i = .ok (key sig) := by
  simp [signature.System.key,signature.System.signature,fetch,read]
  cases sig with
  | Known target => cases target <;> rfl
  | _ => rfl

theorem equation {k : Key} {eq}
    (read : s.equations.val[k.val]? = some eq) :
    signature.System.equation s k = .ok eq := by
  simp [signature.System.equation,fetch,read]

theorem address (stored : observation refs n = some r) :
    ∃ i, written refs.map n = some i ∧ refs.facts.references.val[i.val]? = some r := by
  unfold observation at stored
  exact Option.bind_eq_some_iff.mp stored

def follow (g : graph.Graph) (s : signature.System) (refs : References)
    (term : graph.Term) (route : Route) :=
  match continueAt term route with
  | none => Result.ok none
  | some receiver => roles.link_guard_loop receiver g s refs.facts refs.map

set_option maxHeartbeats 1300000 in
theorem link_step (valid : Present g refs n) (stored : observation refs n = some r)
    (catalog : Catalog s r.receiver) (read : g.nodes.val[n.val]? = some e) :
    roles.link_guard_loop n g s refs.facts refs.map =
      match witness s r.receiver with
      | some k => Result.ok (some k)
      | none => follow g s refs e.term r.route := by
  obtain ⟨i,get,atI⟩ := address stored
  rw [roles.link_guard_loop.eq_def,source valid.place,bind_ok,get]
  have atN := (Admit.expr_iff g _ _).mpr read
  simp only [reference atI,bind_ok]
  cases ns : r.receiver
  case' Runtime o =>
    cases o
    case' some id =>
      have bound := catalog.input _ ns
      have entry := List.getElem?_eq_getElem bound
      generalize val : s.signatures.val[id.val]'bound = sig at entry
      simp [key_read (i := id) entry,witness,entry]
      cases atK : key sig
      case' some k =>
        have index := catalog.link id sig k ns entry atK
        have body := List.getElem?_eq_getElem index
        generalize h : s.equations.val[k.val]'index = b at body
        simp [equation (k := k) body,body]
        cases link : b.link <;> simp
      case' none => simp
  all_goals
    simp [atN,witness]
    unfold follow
    cases e.term <;> try rfl
    rename_i _ _ _ args _
    cases args <;> try rfl
    cases tag : r.route with
    | Extension miss | Intrinsic miss _ => cases miss <;> simp [continueAt,pendingEdge]
    | _ => simp [continueAt,pendingEdge]

end RustM4.Roles
