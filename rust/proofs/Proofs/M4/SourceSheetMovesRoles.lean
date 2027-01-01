import Proofs.M4.SourceSheetMovesRegion
import Proofs.M4.SourceSheetMovesPlain

/-! Separate the role question from registration. Only references to
known signatures in non-callable positions can add an equation read. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

open signature (System Equation Key)
open Configured.SourceFinalSurvey
open Configured.SourceScheduledSettlement (finishes)
open Configured.SourceFinalPlans (empty_selection source_begun)

variable {y z : signature.System} {i : graph.Instance} {ids : List graph.Instance}

open signature.rounds (Reading)
open signature.regions (Regions)
open signature.components (Domain Partition)
open Configured.Idle (one)
variable {r r' : Reading} {ks : Slice Key} {link : Bool} {v : signature.Answer}
  {vs : alloc.vec.Vec (Option signature.Answer)} {t : Turn p}

def Calls (y : System) (order : List graph.Node) : Prop :=
  ∀ n ∈ order, ∀ a i target, signature.System.usage y n = .ok a →
    a.callee = some i → signature.System.signature y i = .ok (.Known target) → a.role = .Callable

/-- Only the role walk on the root, before any reads are recorded. -/
def CallRoles : Prop :=
  ∀ {o : Opening} (q : Picked o), Answers q.toSettled →
    ∀ (p : Survey q) (t : Turn p) keys x seen charged, Start p t keys x seen charged →
      keys.val = [0#usize] → ∀ amount meter,
      budget.scale (core.num.Usize.saturating_sub (alloc.vec.Vec.len p.first.system.equations)
        p.first.system.earlier) 8#usize = .ok amount →
      budget.Meter.allocate p.meter amount = .ok (true,meter) → ∀ d b order,
      signature.equations.Selection.references_loop0 t.start p.before q.u q.f q.map 0#usize
        meter (alloc.vec.Vec.new _) 0#usize = .ok (d,b,order) → Calls d.system order.val

private theorem quiet {key known} : ∀ (ns : List graph.Node) it, Rest it ns → Calls y ns →
    signature.equations.Selection.references_loop1 it y key known = .ok z → z = y := by
  intro ns
  induction ns with
  | nil =>
    intro it rest _ run
    rw [signature.equations.Selection.references_loop1,exhausted rest,bind_ok] at run
    exact (Result.ok_injective run).symm
  | cons n ns ih =>
    intro it rest calls run
    obtain ⟨_,step,tail⟩ := more rest
    rw [signature.equations.Selection.references_loop1,step,bind_ok] at run
    obtain ⟨⟨a,b⟩,record,run⟩ := returned run
    have same : (a,b) = (y,known) := by
      unfold signature.equations.System.record at record
      obtain ⟨use,read,record⟩ := returned record
      cases eq : use.callee with
      | none =>
        rw [eq] at record
        exact (Result.ok_injective record).symm
      | some i =>
        rw [eq] at record
        obtain ⟨info,get,record⟩ := returned record
        cases info with
        | Known target =>
          rw [calls n List.mem_cons_self _ _ _ read eq get] at record
          exact (Result.ok_injective record).symm
        | _ => exact (Result.ok_injective record).symm
    obtain ⟨left,right⟩ := Prod.mk.inj same
    subst a b
    exact ih _ tail (fun i hit => calls _ (List.mem_cons_of_mem _ hit)) run

private theorem references {map} (role : ∀ d b order,
    signature.equations.Selection.references_loop0 c g s f map 0#usize
      m (alloc.vec.Vec.new _) 0#usize = .ok (d,b,order) → Calls d.system order.val)
    (run : signature.equations.Selection.references c g s f map 0#usize m = .ok (d,u)) :
    d.system.equations = c.system.equations := by
  unfold signature.equations.Selection.references at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨⟨x,_,order⟩,walk,run⟩ := returned run
  have wired : Configured.SourceSelecting.Wired (2 ^ UScalarTy.Usize.numBits) c.system :=
    fun k _ => k.hmax
  have toured := Configured.SourceSelecting.order_sound wired _ _ _ _ _ rfl _ walk
  have base : x.system.equations = c.system.equations := by rw [toured.system]
  obtain ⟨opt,_,run⟩ := returned run
  cases opt
  · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨row,_⟩,_,run⟩ := returned run
    cases row <;> cases Result.ok_injective run <;> exact base
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨sys,record,run⟩ := returned run
  have rest : Rest it order.val := by cases Result.ok_injective iter; simp [Rest]
  cases quiet _ _ rest (role _ _ _ walk) record
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨row,_⟩,_,run⟩ := returned run
  cases row <;> cases Result.ok_injective run <;> exact base

theorem root_reads (roles : CallRoles) : RootReads := by
  intro o q answers p t keys x seen charged entry one
  obtain ⟨amount,meter,scale,pay,survey⟩ := entry.charge
  unfold signature.equations.Selection.survey at survey
  obtain ⟨it,iter,survey⟩ := returned survey
  have rest : Rest it [0#usize] := by cases Result.ok_injective iter; simp [Rest,one]
  obtain ⟨_,first,last⟩ := more rest
  rw [signature.equations.Selection.survey_loop,first,bind_ok] at survey
  obtain ⟨e,get,survey⟩ := returned survey
  obtain ⟨⟨_,_⟩,walk,survey⟩ := returned survey
  simp only [uncurry_apply_pair] at survey
  rw [signature.equations.Selection.survey_loop,exhausted last,bind_ok] at survey
  cases Result.ok_injective survey
  have added := (initial_tables p answers).2.2.1
  have same : t.start.system = p.first.system := by rw [entry.start]
  unfold Addition at added
  split at added
  · obtain ⟨link,_,system⟩ := added
    simp [signature.System.equation,fetch,same,system] at get
    subst e
    have back := references (roles q answers p t keys x seen charged entry one amount meter scale pay) walk
    exact ⟨link,by rw [back,same,system]⟩
  simp [signature.System.equation,fetch,same,added] at get

end RustM4.Sheet.SourceSheetMoves.Tables
