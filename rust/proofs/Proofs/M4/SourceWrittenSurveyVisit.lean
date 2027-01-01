import Proofs.M4.SourceWrittenSurveySelection
import Proofs.M4.RoleAt

/-! Inspect a successful visit. Calls to the gate queries change only the
cache. The visit writes its incoming role, and on a bare expression the
resolved callee. The shape of its continuation is independent of the
answers to the role queries. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 SourceSealing.Runs
open SourceChoosing (Kin)
open SourceAnswering (stack_pushed)
open scoped SourceFinalSurvey

variable {c d : signature.Selection} {g h : graph.Graph} {r t : Roles.References}
  {n : graph.Node} {p q : walk.Pending Roles.Step} {xs : Roles.Jobs} {m u : budget.Meter}

private def Cache (c d : signature.Selection) : Prop := d = {c with gates := d.gates}

private instance : Chained Cache := ⟨by
  intro c d e a b
  unfold Cache at *
  rw [b,a]⟩

local macro "gate_step" : tactic => `(tactic| first | (apply finished; rfl) | run_step)

private theorem blocks (c g r n m) : Tells Cache c (signature.roles.Selection.blocks c g r n m) := by
  unfold signature.roles.Selection.blocks
  repeat' gate_step

private theorem lifts (c g r n m) : Tells Cache c (signature.roles.Selection.lifts c g r n m) := by
  unfold signature.roles.Selection.lifts
  repeat' first | apply blocks | gate_step

private theorem breaks (c g r n p m) :
    Tells Cache c (signature.roles.Selection.breaks_positions c g r n p m) := by
  unfold signature.roles.Selection.breaks_positions
  repeat' first | apply lifts | gate_step

private theorem receiver (c g r n p b m) :
    Tells Cache c (signature.roles.Selection.receiver_known c g r n p b m) := by
  unfold signature.roles.Selection.receiver_known
  repeat' first | apply breaks | gate_step

private theorem edge (c g r n q p m) : Tells Cache c (signature.roles.Selection.edge c g r n q p m) := by
  unfold signature.roles.Selection.edge
  repeat' first | apply receiver | gate_step

theorem slot_cache {mode b}
    (call : signature.roles.Selection.breaks_positions c g r n mode m = .ok (b,d,u)) :
    d = {c with gates := d.gates} := breaks _ _ _ _ _ _ _ call

/-- Only fields controlling the order of the visits. -/
def shape : Roles.Step → Roles.Step
  | .Visit i _ => .Visit i .Value
  | .Slot rows j _ => .Slot rows j Roles.quiet
  | .Children i j => .Children i j

def Matches (p : walk.Pending Roles.Step) (xs : Roles.Jobs) : Prop :=
  ∃ ys, Stack p ys ∧ ys.map shape = xs.map shape

/-- What the last visit to a node wrote into the use table. -/
def Mark (g : graph.Graph) (r : Roles.References) (n : graph.Node) (mode : signature.Role)
    (x : signature.Use) : Prop :=
  x.role = mode ∧ ∀ e, g.nodes.val[n.val]? = some e → Roles.bare e.term = true →
    x.callee = Roles.callee g r n

theorem visit {e : graph.Expression} {mode} (read : g.nodes.val[n.val]? = some e)
    (ready : Roles.Present g r n) (stack : Stack p xs)
    (run : signature.roles.Selection.visit c g r n mode p m = .ok (d,q,u))
    (h : graph.Graph) (t : Roles.References) (f : Roles.Inputs) (a : signature.Role) :
    Kin c d ∧ (∃ x, Mark g r n mode x ∧ d.system.uses.val = c.system.uses.val.set n.val x) ∧
      Matches q (Roles.spawn h t f n a e.term ++ xs) := by
  unfold signature.roles.Selection.visit at run
  rw [(Admit.expr_iff ..).mpr read,bind_ok,Roles.form,bind_ok] at run
  obtain ⟨⟨d1,slot,m1,blocked⟩,ask,go⟩ := returned run
  have told : Cache c d1 ∧ slot = mode := by
    cases b : Roles.bare e.term <;> simp only [b,Bool.false_eq_true,↓reduceIte] at ask
    · cases Result.ok_injective ask; exact ⟨rfl,rfl⟩
    obtain ⟨x,_,ask⟩ := returned ask
    obtain ⟨⟨d2,m2,b2⟩,inner,ask⟩ := returned ask
    cases Result.ok_injective ask
    refine ⟨?_,rfl⟩
    cases x with
    | true => cases Result.ok_injective inner; rfl
    | false =>
      obtain ⟨⟨_,_,_⟩,deep,inner⟩ := returned inner
      cases Result.ok_injective inner
      exact blocks _ _ _ _ _ _ deep
  clear run ask
  obtain ⟨same,rfl⟩ := told
  obtain ⟨⟨here,back⟩,at',run⟩ := returned go
  obtain ⟨_,write⟩ := (survey_step% SourceSelecting.visit_sound use_written) n _ at'
  dsimp only at write
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨o,source,run⟩ := returned run
  have call : Roles.bare e.term = true → o = Roles.callee g r n := by
    intro b
    simp only [b,ite_true,Roles.callable ready] at source
    exact (Result.ok_injective source).symm
  let z := {here with role := slot, callee := o, marker := marker, blocked := blocked}
  have known : Mark g r n slot z := by
    refine ⟨rfl,fun x hit b => ?_⟩
    cases Option.some.inj (read.symm.trans hit)
    exact call b
  clear go source call
  unfold Cache at same
  have kin : Kin c {d1 with system := back z} := by
    unfold Kin
    rw [(write z).1,same]
  have change : (back z).uses.val = c.system.uses.val.set n.val z := by rw [(write z).2,same]
  generalize e.term = term at run ⊢
  cases term
  case Dot receiver _ _ rows fallback =>
    obtain ⟨⟨reply,d2,m2⟩,tell,run⟩ := returned run
    have kept : d2 = {{d1 with system := back z} with gates := d2.gates} := edge _ _ _ _ _ _ _ _ tell
    obtain ⟨⟨here1,back1⟩,at1,run⟩ := returned run
    obtain ⟨hit,write1⟩ := (survey_step% SourceSelecting.visit_sound use_written) n _ at1
    dsimp only at hit write1
    rw [kept] at hit write1
    change (back z).uses.val[n.val]? = some here1 at hit
    have old : here1 = z := by
      rw [change,List.getElem?_set] at hit
      simp only [ite_true] at hit
      split at hit
      · exact (Option.some.inj hit).symm
      · cases hit
    obtain ⟨k1,push1,run⟩ := returned run
    obtain ⟨k2,push2,run⟩ := returned run
    obtain ⟨k3,push3,run⟩ := returned run
    cases Result.ok_injective run
    let z1 := {here1 with miss_guard := reply.guard, decisive := reply.decisive}
    refine ⟨?_,⟨z1,?_,?_⟩,?_⟩
    · change Kin c {d2 with system := back1 z1}
      unfold Kin
      rw [(write1 z1).1,kept]
      simp only
      rw [(write z).1,same]
    · unfold z1
      rw [old]
      exact known
    · change (back1 z1).uses.val = _
      rw [(write1 z1).2]
      change (back z).uses.val.set n.val z1 = _
      rw [change,List.set_set]
    · cases rows with
      | none =>
        cases Result.ok_injective push1
        exact ⟨_,stack_pushed (stack_pushed stack push2) push3,rfl⟩
      | some _ =>
        exact ⟨_,stack_pushed (stack_pushed (stack_pushed stack push1) push2) push3,rfl⟩
  case Call function args =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨_,push2,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨kin,⟨z,known,change⟩,_,stack_pushed (stack_pushed stack push) push2,rfl⟩
  case Grace | Capture | List | Select | Spread | Unary | Binary | Comparison =>
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨kin,⟨z,known,change⟩,_,stack_pushed stack push,rfl⟩
  all_goals
    cases Result.ok_injective run
    exact ⟨kin,⟨z,known,change⟩,_,stack,rfl⟩

end RustM4.Configured.SourceWrittenSurvey
