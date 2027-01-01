import Proofs.M4.SourceSheetMovesConflict
import Proofs.M4.SourceRunsChecks

/-! A concrete trace for `F()=true` followed by `F(true*)`. Check the
solver return with the same kernel simulation as SourceRunsChecks. -/

namespace RustM4.Sheet.SourceSheetMoves.Example

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open RustM4.SourceRuns

def sample : Text := Slice.from [70#u16,40#u16,41#u16,61#u16,116#u16,114#u16,117#u16,101#u16,10#u16,70#u16,40#u16,116#u16,114#u16,117#u16,101#u16,42#u16,41#u16]
  (by simp; scalar_tac)

noncomputable def text := Vect.of [70,40,41,61,116,114,117,101,10,70,40,116,114,117,101,42,41]

noncomputable def start := do
  let d ← KernelRuns.parser.parse text 1000 .Native
  let l ← KernelRuns.acquire text d .Native Vect.empty policy' none
  let a ← KernelRuns.begin l
  some a.1

noncomputable def read (n : KernelRuns.graph.Expression) : Bool :=
  KernelRuns.graph.Expression.rec (motive := fun _ => Bool)
    (fun t _ _ => KernelRuns.graph.Term.rec (motive := fun _ => Bool)
      (fun _ => false) (fun _ _ => false) (fun _ => false) false (fun _ => true)
      (fun _ => false) false (fun _ _ _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ => false)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ => false) t) n

noncomputable def entries (g : KernelRuns.graph.Graph) : List Bool :=
  KernelRuns.graph.Graph.rec (motive := fun _ => List Bool)
    (fun _ _ _ nodes _ _ _ _ _ => nodes.items.map read) g

noncomputable def member (g : KernelRuns.graph.Graph) : Option Nat := do
  let b ← g.body 0
  KernelRuns.graph.Algorithm.rec (motive := fun _ => Option Nat)
    (fun _ _ _ _ _ _ _ _ _ ps _ _ _ => ps.get 0) b

noncomputable def direct (f : KernelRuns.«structure».Facts) : Option Nat := do
  let r ← f.reference 1
  KernelRuns.«structure».Reference.rec (motive := fun _ => Option Nat)
    (fun res _ _ _ _ _ _ _ => KernelRuns.«structure».Resolution.rec
      (motive := fun _ => Option Nat) none none none none (fun _ => none)
      some (fun _ _ => none) (fun _ => none) res) r

noncomputable def ready (f : KernelRuns.«structure».Facts) : Bool :=
  KernelRuns.«structure».Facts.rec (motive := fun _ => Bool) (fun _ _ _ b _ _ _ _ _ _ _ => b) f

noncomputable def enough (w r n s : Nat) (m : KernelRuns.budget.Meter) : Bool :=
  KernelRuns.budget.Meter.rec (motive := fun _ => Bool)
    (fun a b c d e f g h fail cancel => fail.isNone && cancel.isNone &&
      decide (a + (2*(w/4)+32779) ≤ e) && decide (b + (2*(r/4)+1) ≤ f) &&
      decide (c + 2*(n/4) ≤ g) && decide (d + 2*(s/4) ≤ h)) m

noncomputable def budget (m t : KernelRuns.budget.Meter) : Bool :=
  KernelRuns.budget.Meter.rec (motive := fun _ => Bool)
    (fun _ _ _ _ w r n s _ _ => enough w r n s t) m

abbrev Receipt := List Bool × Option Nat × Option Nat × Bool × Bool

noncomputable def inspect (a : KernelRuns.Analysis) : Option Receipt :=
  KernelRuns.Analysis.rec (motive := fun _ => Option Receipt)
    (fun d _ _ _ g _ _ _ s f m _ _ _ _ _ _ _ _ _ =>
      KernelRuns.materialization.Deferred.rec (motive := fun _ => Option Receipt)
        (fun _ _ _ layers _ _ _ _ _ _ => do
          let p ← KernelRuns.«structure».settle g s f layers m
          some (entries g,member g,direct p.2.1,ready p.2.1,budget m p.2.2.2)) d) a

theorem checked : start.bind inspect =
    some ([false,true,false,false,false],some 0,some 0,true,true) := by by_running

private noncomputable def verdict : KernelRuns.Analysis → Option Unit :=
  KernelRuns.Analysis.rec (motive := fun _ => Option Unit)
    (fun _ _ v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => KernelRuns.Look.admitted v)

private theorem executes :
    (KernelRuns.analyze text 1000 .Native).bind verdict = some () := by by_running

theorem accepted : ∃ a, analyze sample lexer.MAX_NOTICES .Native = .ok a ∧
    a.admission = some .Admitted := by
  obtain ⟨copy,run,ok⟩ := Option.bind_eq_some_iff.mp executes
  have same := Lists.of (nums_items sample.val)
  obtain ⟨a,analysis,paired⟩ := KernelRuns.analyze.same _ sample same _ lexer.MAX_NOTICES
    (by rw [lexer.MAX_NOTICES]; rfl) _ .Native .Native _ run
  have relation : ∀ {y x}, KernelRuns.Analysis.same y x → verdict y = some () →
      x.admission = some .Admitted := by
    intro y x proof seen
    induction proof using KernelRuns.Analysis.same.rec
    obtain ⟨_,admitRun,_⟩ := KernelRuns.Look.admitted.same _ _ (by assumption) () seen
    exact Look.admitted_ok admitRun
  exact ⟨a,analysis,relation paired ok⟩

end RustM4.Sheet.SourceSheetMoves.Example
