import Proofs.M4.SourceSheetExposurePublication
import Proofs.M4.SourceSheetExposureReached

/-! Why the work margin matters. Even a clear meter with the original
limits and a history of permitted charges can fail at the very first
body. This tests the information in the meter invariants. It does not
claim that resolution of a worksheet consumes the last unit. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {a : Analysis} {w : syntax.Worksheet} {m : budget.Meter}

private theorem first_body {d j r} (h : Board a d j r) :
    ∃ tail, a.scopes.order.val = 0#usize :: tail := by
  cases h with
  | literal _ _ eq _ | application _ _ eq _ _ => exact ⟨_,eq⟩

private theorem stopped (h : Ready a w) (clear : m.failure = none) (full : m.work = m.max_work)
    (bare : ∀ f, exposure.rows.Flow.row_inputs f a.program (some 0#usize) = .ok none) :
    ∃ e k, exposure.derive a.program a.scopes a.facts a.map (some 0#usize) true m = .ok (e,k) ∧
      e.complete = false ∧ k.failure = some (.Work m.max_work) := by
  obtain ⟨f,make,clock,links,_,plan,fresh⟩ := Access.setup_slots h.layout m h.space
  obtain ⟨ns,head⟩ := first_body h.board
  have rest : Rest ⟨alloc.vec.Vec.deref a.scopes.order,0⟩ (0#usize::ns) := by simp [Rest,head]
  obtain ⟨_,one,_⟩ := more rest
  let k := {m with failure := some (.Work m.max_work)}
  have tick : budget.Meter.spend f.clock 1#usize = .ok (false,k) := by
    simp [clock,budget.Meter.spend,lift,RustM3.sub_val,full,budget.Meter.stop,clear,k]
  let g := {f with clock := k}
  have walk : exposure.collect.Flow.collect f a.program a.scopes a.facts a.map (some 0#usize) =
      .ok g := by
    rw [exposure.collect.Flow.collect,core.slice.Slice.iter,bind_ok,
      exposure.collect.Flow.collect_loop0,one,bind_ok]
    simp [tick,g]
  have ok : Quiet a g := (Quiet.start (a := a) links plan fresh).clock k
  obtain ⟨_,members,_⟩ := Configured.Idle.classify_members (x := g) h.layout plan
  simp only [exposure.derive,ite_true,clear,core.option.Option.is_some,Option.isSome,
    Bool.false_eq_true,ite_false,make,bind_ok,walk,ok.solve,members,bare]
  simp [g,k,exposure.Exposure.withheld,exposure.levels.Levels.empty]

private theorem exhaust (h : Within m) (clear : m.failure = none) :
    History m {m with work := m.max_work} := by
  let n := core.num.Usize.saturating_sub m.max_work m.work
  have sum : core.num.Usize.saturating_add m.work n = m.max_work := by
    have low := h.time
    have big : m.max_work.val ≤ Usize.max := by scalar_tac
    apply UScalar.eq_of_val_eq
    simp only [n,Structural.saturated,RustM3.sub_val]
    omega
  apply History.spend (n := n) (b := true)
  simp only [budget.Meter.spend,lift,bind_ok,h.cancel,sum]
  rw [ite_eq_right (show ¬ n > n from lt_irrefl _),bind_ok]
  simp [core.option.Option.is_none,clear]

/-- With the same worksheet and the same completed scopes, a final
legal charge using up the work margin causes an actual withheld return. -/
theorem exhausted_work {t p g l x row c s r u} (entry : Entered t p g l x row c)
    (start : Started l m s) (run : resolve s l.root = .ok r) (post : Solved t g l r p.worksheet)
    (cover : scope.Scopes.complete r.scopes r.program = .ok u) :
    let q := {r.meter with work := r.meter.max_work}
    History m q ∧ Within q ∧ q.failure = none ∧
    ∃ e k, exposure.derive r.program u r.facts r.map (some 0#usize) true q = .ok (e,k) ∧
      e.complete = false ∧ k.failure = some (.Work q.max_work) := by
  obtain ⟨clear,ready,_⟩ := reached entry start run post cover
  obtain ⟨_,within,_⟩ := limits entry start run post.complete post.clear
  obtain ⟨trace,path,_⟩ := resolution start run post.complete post.clear
  obtain ⟨_,_,_,load⟩ := entry.acquired
  have root := trace.root.trans (start.fields.root.trans load.root)
  have last := exhaust within clear
  exact ⟨path.trans last,last.within within,clear,
    stopped (m := {r.meter with work := r.meter.max_work}) ready clear rfl
      (fun _ => row_inputs (a := r) post root)⟩

end RustM4.Sheet.SourceSheetExposure
