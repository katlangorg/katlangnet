import Proofs.M4.SourceSelectingBase
import Proofs.M4.RootReturns

/-! Every guard that the walk over a body finds is a registered equation. The
steps of the walk carry guards from the signatures to the recorded uses. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement Access.Root

/-- A guard below `N`. -/
def Below (N : Nat) (o : Option signature.Key) : Prop := ∀ k, o = some k → k.val < N

/-- A role whose guard is below `N`. -/
def Under (N : Nat) (r : signature.Role) : Prop := ∀ k, r = .Guarded k → k.val < N

/-- A step of the walk whose guards are below `N`. -/
def Fine (N : Nat) : signature.roles.Step → Prop
  | .Visit _ r => Under N r
  | .Children _ _ => True
  | .Slot _ _ a => Below N a.guard

/-- The known equations of a system are below `N`. -/
def Wired (N : Nat) (y : signature.System) : Prop :=
  ∀ k, signature.Signature.Known (.Equation k) ∈ y.signatures.val → k.val < N

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {N : Nat}
  {c : signature.Selection} {y : signature.System} {r : signature.roles.References}

theorem Below.none' : Below N none := fun _ h => by cases h

private theorem key_below (h : Wired N y) (i : graph.Instance) : Returns (Below N) (signature.System.key y i) := by
  intro o run
  unfold signature.System.key at run
  obtain ⟨x,read,run⟩ := returned run
  unfold signature.System.signature at read
  simp only [deref_val,fetch,bind_ok] at read
  cases at' : y.signatures.val[i.val]? with
  | none => simp [at'] at read
  | some v =>
    simp only [at'] at read
    have mem := List.mem_of_getElem? at'
    obtain rfl := Result.ok_injective read
    intro k eq
    cases v with
    | Known z =>
      cases z with
      | Equation e =>
        cases (Result.ok_injective run).trans eq
        exact h _ mem
      | External _ => cases Result.ok_injective run; cases eq
    | Family _ => cases Result.ok_injective run; cases eq
    | Absent => cases Result.ok_injective run; cases eq

/-- Without a key the walk goes on to the receiver of the edge, or it ends. -/
local macro "onward" run:ident ih:ident : tactic => `(tactic| (
  obtain ⟨e,_,next⟩ := returned $run
  generalize e.term = term at next
  cases term
  case Dot receiver _ _ o2 _ =>
    cases o2 with
    | some _ => cases Result.ok_injective next; exact .none'
    | none =>
      obtain ⟨b,_,next⟩ := returned next
      cases b with
      | true => exact $ih _ _ next
      | false => cases Result.ok_injective next; exact .none'
  all_goals (cases Result.ok_injective next; exact .none')))

theorem link_below (h : Wired N y) : ∀ n, Returns (Below N) (signature.roles.link_guard_loop n g y f t) := by
  apply signature.roles.link_guard_loop.fixpoint_induct g y f t
    (motive := fun loop => ∀ n, Returns (Below N) (loop n))
  · frame_admissible
  · intro loop ih n o run
    dsimp only at run
    obtain ⟨a,_,run⟩ := returned run
    cases a with
    | none => cases Result.ok_injective run; exact .none'
    | some raw =>
      obtain ⟨x,_,run⟩ := returned run
      generalize x.receiver = way at run
      cases way with
      | Runtime o1 =>
        cases o1 with
        | none => onward run ih
        | some i =>
          obtain ⟨o2,key,run⟩ := returned run
          have low := key_below h i o2 key
          cases o2 with
          | none => onward run ih
          | some k =>
            obtain ⟨e,_,run⟩ := returned run
            split at run
            · cases Result.ok_injective run
              exact low
            · onward run ih
      | _ => onward run ih

theorem role_under {o : Option signature.Key} (h : Below N o) (b : Bool) :
    Returns (Under N) (signature.roles.role b o) := by
  intro r run
  unfold signature.roles.role at run
  cases b with
  | false => cases Result.ok_injective run; intro k eq; cases eq
  | true =>
    cases o with
    | none => cases Result.ok_injective run; intro k eq; cases eq
    | some k => cases Result.ok_injective run; intro k' eq; cases eq; exact h k rfl

end RustM4.Configured.SourceSelecting
