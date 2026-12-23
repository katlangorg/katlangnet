import Relations.Gate

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern NeedSource)

/-- Index-level correspondence also distinguishes equal cells at different
addresses. All operations in this relation use unbounded naturals. -/
def Located (ps : List NeedPattern) (n i : Nat) : Source → Prop
  | .Cell j =>
    j.val < n ∧
    match ps.findIdx? NeedPattern.isCollecting with
    | none => j.val = i
    | some c =>
      (i < c ∧ j.val = i) ∨ (c < i ∧ j.val = i + (n + 1 - ps.length) - 1)
  | .Collector first past =>
    ps.findIdx? NeedPattern.isCollecting = some i ∧ first.val = i ∧
    past.val = i + (n + 1 - ps.length) ∧ first.val ≤ past.val ∧ past.val ≤ n

/-- Interpret the original cell or half-open range, preserving its identity. -/
def readSource {α : Type} (cells : List α) : Source → NeedSource α
  | .Cell j =>
    match cells[j.val]? with
    | some x => .cell x
    | none => .missing
  | .Collector first past => .collector ((cells.drop first.val).take (past.val - first.val))

/-- The extra guard is for the natural-number observer only. The source theorem
discharges it at every position using the actual size field of the plan. -/
def observeAt {α : Type} (p : Plan) (cells : List α) (i : Nat) : Result (NeedSource α) :=
  if h : i < 2 ^ UScalarTy.Usize.numBits then do
    let projected ← Plan.source p (Usize.ofNatCore i h)
    match projected with
    | some src => .ok (readSource cells src)
    | none => .ok .missing
  else .fail .integerOverflow

def observe {α : Type} (p : Plan) (cells : List α) : Result (List (NeedSource α)) :=
  (List.range p.positions.val).mapM (observeAt p cells)

def Ordered {α : Type} (ps : List NeedPattern) (cells : List α)
    (sources : List (NeedSource α)) : Prop :=
  match ps.findIdx? NeedPattern.isCollecting with
  | none => sources = cells.map NeedSource.cell
  | some c =>
    let width := cells.length + 1 - ps.length
    sources = (cells.take c).map NeedSource.cell ++
      .collector ((cells.drop c).take width) :: (cells.drop (c + width)).map NeedSource.cell

end RustBinder
