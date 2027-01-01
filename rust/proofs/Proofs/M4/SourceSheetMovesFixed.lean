import Proofs.M4.SourceLocatingSettled

/-! The header flag in each summary, and the empty inputs of written
bodies. We strengthen the summary component of the stored-handle
invariant, reusing the loop proofs for handle preservation. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Configured.SourceScheduledSettlement (Reads)
open Configured.SourceScheduledReports (Stands)
open Configured.SourceLocating
open Configured.SourceScheduledRewriting (edited_at)

variable {g : graph.Graph} {f t : «structure».Facts} {i : graph.Instance} {x : Summary}

theorem read_summary : Facts.summary f i = .ok x ↔ f.summaries.val[i.val]? = some x := by
  simp only [Facts.summary,fetch,deref_val,bind_ok]
  cases f.summaries.val[i.val]? <;> simp

theorem edit_summary {back} (run : Facts.edit f i = .ok (x,back)) :
    f.summaries.val[i.val]? = some x := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some _ =>
    simp only [Facts.edit,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    rfl

def Header (g : graph.Graph) (i : graph.Instance) (x : Summary) :=
  ∀ a, g.bodies.val[i.val]? = some a →
    (a.kind = .Written → x.inferred = false ∧ x.complete = true ∧ x.inputs.val = []) ∧
    (a.kind = .Inferred → a.assignment = none → x.inferred = true)

def Headers (g : graph.Graph) (v : alloc.vec.Vec Summary) :=
  ∀ (i : graph.Instance) x, v.val[i.val]? = some x → Header g i x

theorem Headers.write {back} (h : Headers g f.summaries) (run : Facts.edit f i = .ok (x,back))
    (v : Summary) (head : Header g i v) : Headers g (back v).summaries := by
  rw [(edited_at run).2]
  intro j y hit
  change (RustM3.write f.summaries i v).val[j.val]? = some y at hit
  rw [RustM3.write_val] at hit
  by_cases same : i.val = j.val
  · cases UScalar.eq_of_val_eq same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp (edit_summary run)).choose] at hit
    cases hit
    exact head
  exact h _ _ ((List.getElem?_set_ne same).symm.trans hit)

namespace Guard

structure Lodged (g : graph.Graph) (f : «structure».Facts) : Prop where
  size : f.summaries.val.length = g.bodies.val.length
  kept : (∀ x ∈ f.summaries.val, Resting g x) ∧ Headers g f.summaries
  levels : ∀ r ∈ f.references.val, Stands g r.resolution
  heads : ∀ r ∈ f.references.val, Headed g r.open
  answers : ∀ r ∈ f.offers.answers.entries.val, Stands g r

theorem Lodged.base (h : Lodged g f) : Configured.SourceLocating.Lodged g f :=
  ⟨h.size,h.kept.1,h.levels,h.heads,h.answers⟩

theorem raise (old : Configured.SourceLocating.Lodged g f) (good : Headers g f.summaries) :
    Lodged g f := ⟨old.size,⟨old.kept,good⟩,old.levels,old.heads,old.answers⟩

private theorem Lodged.same (h : Lodged g f) (one : t.summaries = f.summaries)
    (two : t.references = f.references) (three : t.offers.answers = f.offers.answers) :
    Lodged g t := raise (h.base.same one two three) (by rw [one]; exact h.kept.2)

private theorem Seated.publish {s u : scope.Scopes} {f : «structure».Facts} {i : graph.Instance}
    (h : Seated g s) (low : Lodged g f)
    (run : inputs.Facts.publish_inputs f g s i = .ok u) : Seated g u :=
  Configured.SourceLocating.Seated.publish h low.base run

private def flag (x : Summary) := (x.complete,x.inferred)

private theorem Lodged.edit {i : graph.Instance} {x back} (h : Lodged g f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary)
    (same : v.detected = x.detected ∧ v.inputs = x.inputs := by exact ⟨rfl,rfl⟩)
    (eq : flag v = flag x := by rfl) : Lodged g (back v) := by
  refine raise (h.base.edit run v same) (h.kept.2.write run v ?_)
  intro a get
  have old := h.kept.2 _ _ (edit_summary run) a get
  obtain ⟨c,d⟩ := Prod.mk.inj eq
  refine ⟨fun kind => ?_,fun k h => d.trans (old.2 k h)⟩
  obtain ⟨one,two,nil⟩ := old.1 kind
  exact ⟨d.trans one,c.trans two,by rw [same.2,nil]⟩

private theorem Lodged.complete {i : graph.Instance} {x back} (h : Lodged g f)
    (run : Facts.edit f i = .ok (x,back)) {v} (good : Header g i v) :
    Lodged g (back {x with complete := v.complete}) := by
  refine raise (h.base.edit run _) (h.kept.2.write run _ ?_)
  intro a get
  have old := h.kept.2 _ _ (edit_summary run) a get
  exact ⟨fun kind => ⟨(old.1 kind).1,((good _ get).1 kind).2.1,(old.1 kind).2.2⟩,old.2⟩

structure Layered (g : graph.Graph) (l : Layers) (f : «structure».Facts) : Prop where
  raw : Lodged g l.raw
  lower : Lodged g l.lower
  here : Lodged g f

private theorem keepFlag {x y : Summary} {i : graph.Instance}
    (run : Summary.keep_marker x i = .ok y) : flag y = flag x := by
  cases Result.ok_injective run
  rfl

section
open Lean

private def src := `RustM4.Configured.SourceLocating
private def dst := `RustM4.Sheet.SourceSheetMoves.Guard

private def specialize (env : Environment) (n : Name) : Option Name := do
  let user := privateToUserName n
  guard (src.isPrefixOf user)
  let key := user.replacePrefix src dst
  if env.contains key then return key
  let privateKey := mkPrivateName env key
  if env.contains privateKey then return privateKey
  let some (.thmInfo info) := env.find? n | none
  guard (info.type.getUsedConstants.any fun d =>
    d == ``Configured.SourceLocating.Lodged || d == ``Configured.SourceLocating.Layered)
  return privateKey

/-- Each ordinary summary edit gets the additional proof by reflexivity.
The two layer initializations and the actual input computation are
handled separately. -/
private def addFlags : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | .succ k, e => e.replace fun t => do
    guard (t.isAppOfArity ``Lodged.edit 9)
    let x := t.getAppArgs[3]!
    let nested := mkAppN t.getAppFn (t.getAppArgs.map (addFlags k))
    let proof := t.getAppArgs[8]!
    if proof.isAppOfArity (mkPrivateNameCore `Proofs.M4.SourceLocatingSteps
        `RustM4.Configured.SourceLocating.marker_kept) 4 then
      return mkApp nested (mkAppN (mkConst ``keepFlag) proof.getAppArgs)
    return mkApp nested (mkApp2 (mkConst ``Eq.refl [1]) (mkApp2 (mkConst ``Prod [0,0])
      (mkConst ``Bool) (mkConst ``Bool)) (mkApp (mkConst ``flag) x))

private def replaceNames (env : Environment) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const n us => (specialize env n).map fun key => .const key us
    | _ => none

private def replay : Nat → Name → CoreM Unit
  | 0, n => throwError "too many nested solver lemmas at {n}"
  | .succ depth, n => do
    let env ← getEnv
    let some key := specialize env n | return
    if env.contains key then return
    let .thmInfo info ← getConstInfo n | throwError "expected a theorem at {n}"
    for dep in info.value.getUsedConstants do
      replay depth dep
    let env ← getEnv
    addDecl (.thmDecl {
      «name» := key
      levelParams := info.levelParams
      type := replaceNames env info.type
      value := addFlags 12 (replaceNames env info.value) })

set_option maxHeartbeats 6000000 in
run_cmd do
  Elab.Command.liftCoreM do
    replay 100 ``Configured.SourceLocating.Lodged.project
    replay 100 ``Configured.SourceLocating.cycled
    replay 100 ``Configured.SourceLocating.finished
    replay 100 ``Configured.SourceLocating.marked_layers
    for target in [`Lodged.providers,`Lodged.transport,`Lodged.direct] do
      replay 100 (mkPrivateNameCore `Proofs.M4.SourceLocatingSteps (src ++ target))
    let origin := mkPrivateNameCore `Proofs.M4.SourceLocatingSteps (src ++ `Lodged.detect)
    let info ← getConstInfo origin
    addDecl (.thmDecl {
      «name» := mkPrivateName (← getEnv) (dst ++ `baseDetect)
      levelParams := []
      type := info.type
      value := mkConst origin })

end
private theorem Lodged.detect {s i c u d} (h : Lodged g f) (reads : Reads g) (seat : Seated g s)
    (run : inputs.Facts.detect f g s i c = .ok (t,u,d)) : Lodged g t ∧ Seated g u := by
  obtain ⟨reached,after⟩ := baseDetect h.base reads seat run
  refine ⟨raise reached ?_,after⟩
  rw [inputs.Facts.detect] at run
  obtain ⟨v,read,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h.kept.2
  next miss =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,write,run⟩ := returned run
  obtain ⟨⟨_,y⟩,change,run⟩ := returned run
  have old : x = y := by
    split at change
    · exact (Prod.mk.inj (Result.ok_injective change)).2
    obtain ⟨_,_,change⟩ := returned change
    exact (Prod.mk.inj (Result.ok_injective change)).2
  subst y
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact h.kept.2.write write _ fun a get =>
    ⟨fun kind => (miss ((h.kept.2 i v (read_summary.mp read) a get).1 kind).2.1).elim,
      (h.kept.2 i x (edit_summary write) a get).2⟩

set_option maxHeartbeats 1500000 in
private theorem stepped {l k : Layers} {s u : scope.Scopes} {i : graph.Instance}
    {c d : Changes} (h : Layered g l f) (reads : Reads g) (seat : Seated g s) (fair : Fair g c)
    (run : Layers.step l g s f i c = .ok (k,u,t,d)) : Layered g k t ∧ Seated g u := by
  rw [Layers.step] at run
  obtain ⟨own,summary,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r3,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r6,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l3,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l6,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l7,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f3,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,f4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f6,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨raw,lower,formation⟩ := h
  have good := formation.kept.2 _ _ (read_summary.mp summary)
  obtain ⟨a,fa⟩ := ((raw.complete r1 good).edit r2 _).project fair seat.levels r3
  have fa := ((fa.same (providers_log r4)).same (transport_log r5)).same (direct_log r6)
  obtain ⟨b,fb⟩ := (((lower.complete l1 good).edit l2 _).edit l3 _).project fa seat.levels l4
  have fb := ((fb.same (providers_log l5)).same (transport_log l6)).same (direct_log l7)
  obtain ⟨e,_⟩ := (formation.edit f1 _).project fb seat.levels f2
  obtain ⟨e,seat⟩ := (e.providers f3).detect reads seat f4
  exact ⟨⟨((a.providers r4).transport r5).direct r6,((b.providers l5).transport l6).direct l7,
    (e.transport f5).direct f6⟩,seat⟩

set_option maxHeartbeats 6000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    replay 100 (Lean.mkPrivateNameCore `Proofs.M4.SourceLocatingSettled (src ++ `solved))

theorem solve_headers {z s : scope.Scopes} {x v : «structure».Facts}
    {m b : budget.Meter} {k} (reads : Reads g) (extend : Facts.extend x g z = .ok v)
    (first : Configured.SourceLocating.Lodged g v) (seat : Seated g z)
    (good : Headers g v.summaries) (run : solve.run g z v ⟨x,x⟩ m = .ok (s,f,k,b)) :
    Headers g f.summaries :=
  (solved reads extend (raise first good) seat run).1.kept.2

end Guard
end RustM4.Sheet.SourceSheetMoves
