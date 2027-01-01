import Proofs.M4.SourceSheetMovesFront
import Proofs.M4.SourceSheetMovesReadback
import Proofs.M4.SourceFinalSurveyOrder
import Proofs.M4.IdleNames

/-! All old read sites, including the ones outside the survey. A
private declaration cannot be the public prelude directive. -/

namespace RustM4.Sheet.SourceSheetMoves.Audit

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)
open Configured.SourceLocating (before)
open Access.Root
open reports.detection

variable {o : Opening} {q : Edited o} {a : Settled o} {n : graph.Node} {k : graph.Name}
  {id : graph.Instance} {d v : reports.Reports} {s u : State} {g : graph.Graph}

private theorem state (a : Settled o) :
    Configured.Schedule.Settled o.l o.s a.u a.f a.layers a.a :=
  ⟨o.input,⟨none,o.start.run⟩,a.settle⟩

private theorem private_member (clean : a.a.failure = none) {c : Cast} (same : o.c = some c) :
    c.member ≠ a.f.prelude.directive := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,got,_⟩ := o.input
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,read⟩,_⟩,_⟩ := Configured.Idle.acquired_catalogue got
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  rw [same] at scene
  generalize o.p.worksheet = w at scene
  cases scene with
  | call _ _ clause =>
    rw [(Configured.SourceFinalSurvey.settled (state a) clean).2.2]
    intro eq
    have mem := clause.member
    rw [eq] at mem
    have off := congrArg graph.Property.public (Option.some.inj (mem.symm.trans read))
    cases clause.hidden.symm.trans off

private theorem parameter (answers : Answers a) {c : Cast} (same : o.c = some c)
    (read : Reads o.l.program c.item k) : Points a.f c.item (.Parameter c.prop.body) := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  rw [same] at scene
  generalize o.p.worksheet = w at scene
  cases scene with
  | call _ _ clause =>
    apply answers.formal _ same _ read
    obtain ⟨e,get,form⟩ := read
    have item := clause.item
    generalize «syntax».Application.body _ = b at item
    cases item with
    | constant hit atom =>
      cases Option.some.inj (hit.symm.trans get)
      rw [form] at atom
      cases atom
    | read hit term _ _ mem kind eq =>
      cases Option.some.inj (hit.symm.trans get)
      cases term.symm.trans form
      obtain ⟨_,_,_,_,entry⟩ := a.binding same mem kind
      rw [eq] at entry
      exact ⟨_,entry⟩

def Quiet (a : Settled o) (n : graph.Node) : Prop :=
  Points a.f n .Unused ∨ (∃ i, Points a.f n (.Parameter i)) ∨
    ∃ m, Points a.f n (.Direct m) ∧ m ≠ a.f.prelude.directive

theorem quiet (clean : a.a.failure = none) (answers : Answers a)
    (read : Reads o.l.program n k) : Quiet a n := by
  by_cases placed : Placed a.u n
  · obtain ⟨l,mem,here⟩ := placed
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    cases (indexed a i l get n here).1 with
    | inner eq => exact .inr (.inl ⟨_,parameter answers eq read⟩)
    | top shape =>
      obtain ⟨e,get,form⟩ := read
      cases shape with
      | constant hit atom =>
        cases Option.some.inj (hit.symm.trans get)
        rw [form] at atom
        cases atom
      | call hit kind | spread hit kind =>
        cases Option.some.inj (hit.symm.trans get)
        cases kind.symm.trans form
      | callee eq hit call spelling =>
        exact .inr (.inr ⟨_,answers.direct _ eq _ _ _ _ hit call spelling,private_member clean eq⟩)
  exact .inl (Offsite.spare a clean _ _ read placed)

theorem nodes (q : Edited o) : o.l.program.nodes.val <+: q.z.nodes.val := by
  have same : q.k.nodes = q.h.nodes := by rw [q.toPicked.lists.eq]
  exact q.toDetected.kept.nodes.trans (by rw [←same]; exact q.kept.nodes)

theorem summary {x} (get : «structure».Facts.summary a.f id = .ok x) :
    ∀ n ∈ x.detected.val, n.val < o.l.program.nodes.val.length := by
  have old := (Configured.SourceLocating.settled_lodged (state a)).1
  rw [o.start.fields.table] at old
  exact (old.kept _ (List.mem_of_getElem? (read_summary.mp get))).1

theorem placed {l} (get : a.u.levels.val[id.val]? = some l) :
    ∀ row ∈ l.written.val, Placed a.u row.value := by
  obtain ⟨_,_,_,_,_,_,built,_⟩ := Configured.SourceSettling.settled_built (state a)
  exact built.rows _ (List.mem_of_getElem? get)

end RustM4.Sheet.SourceSheetMoves.Audit
