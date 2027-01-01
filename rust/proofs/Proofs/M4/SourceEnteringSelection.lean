import Proofs.M4.SourceScheduledReadingsLimit
import Proofs.M4.Builder
import Proofs.Frames

/-! A selection makes lists of patterns only. The expressions, the rows and the
chains of its program stay as they are, and it records stored expressions only.
The command `keep_tables` proves this for every function below a given one that
passes a program or a selection on. It reads them from the extracted code. Only
the function that records the expressions of a body is named here. -/

open Lean Elab Command Meta

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel
open Access Access.Root

variable {α β : Type} {c : graph.Graph}

/-- Every recorded expression is stored. -/
private def Filled (c : graph.Graph) (rows : alloc.vec.Vec (alloc.vec.Vec graph.Node)) : Prop :=
  ∀ v ∈ rows.val, ∀ n ∈ v.val, n.val < c.nodes.val.length

-- What a value has to do with the program `c`, by the type of the value.
@[reducible] private def OfGraph (c h : graph.Graph) : Prop :=
  h.nodes = c.nodes ∧ h.rows = c.rows ∧ h.links = c.links
@[reducible] private def OfSystem (c : graph.Graph) (s : signature.System) : Prop := Filled c s.rows
@[reducible] private def OfSelection (c : graph.Graph) (s : signature.Selection) : Prop :=
  Filled c s.system.rows
@[reducible] private def OfEditor (c : graph.Graph) (f : β → signature.System) : Prop :=
  ∀ x, Filled c (f x).rows
private def Both (P : α → Prop) (Q : β → Prop) (x : α × β) : Prop := P x.1 ∧ Q x.2
private def Last (Q : β → Prop) (x : α × β) : Prop := Q x.2
private def First (P : α → Prop) (x : α × β) : Prop := P x.1

section
variable {P : α → Prop} {Q : β → Prop} {R : α × β → Prop}

private theorem from_both (h : ∀ a, P a → ∀ b, Q b → R (a,b)) : ∀ x, Both P Q x → R x :=
  fun x f => h x.1 f.1 x.2 f.2
private theorem from_last (h : ∀ a b, Q b → R (a,b)) : ∀ x, Last Q x → R x := fun x f => h x.1 x.2 f
private theorem from_first (h : ∀ a, P a → ∀ b, R (a,b)) : ∀ x, First P x → R x := fun x f => h x.1 f x.2
private theorem from_any (h : ∀ a b, R (a,b)) : ∀ x, R x := fun x => h x.1 x.2

private theorem to_both {a : α} {b : β} (x : P a) (y : Q b) : Both P Q (a,b) := ⟨x,y⟩
private theorem to_last {a : α} {b : β} (y : Q b) : Last Q (a,b) := y
private theorem to_first {a : α} {b : β} (x : P a) : First P (a,b) := x
end

private theorem added {v w : alloc.vec.Vec (alloc.vec.Vec graph.Node)} (old : Filled c v)
    (eq : w.val = v.val ++ [alloc.vec.Vec.new graph.Node]) : Filled c w := by
  intro x mem n hit
  rw [eq,List.mem_append,List.mem_singleton] at mem
  obtain mem | rfl := mem
  · exact old x mem n hit
  · simp at hit

private theorem edited {f : β → signature.System} (h : OfEditor c f) (x : β) : OfSystem c (f x) := h x
private theorem chosen {s : signature.Selection} (h : OfSystem c s.system) : OfSelection c s := h

/-- Every result of `r` is as `P` says. -/
private structure Kept (c : graph.Graph) (P : α → Prop) (r : Result α) : Prop where
  run : Returns P r

section
variable {P : α → Prop} {Q : β → Prop}

private theorem Kept.ok (a : α) (fit : P a) : Kept c P (.ok a) := by
  refine ⟨fun b run => ?_⟩
  cases Result.ok_injective run
  exact fit

private theorem Kept.fail (e : Error) : Kept c P (.fail e : Result α) :=
  ⟨fun _ run => by simp at run⟩

private theorem Kept.step {m : Result α} {k : α → Result β} (one : Kept c P m)
    (tail : ∀ a, P a → Kept c Q (k a)) : Kept c Q (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,now,rest⟩ := returned run
  exact (tail a (one.run a now)).run b rest

private theorem Kept.push {v : alloc.vec.Vec α} {x : α} {k : alloc.vec.Vec α → Result β}
    (tail : ∀ w : alloc.vec.Vec α, w.val = v.val ++ [x] → Kept c Q (k w)) :
    Kept c Q (Aeneas.Std.bind (alloc.vec.Vec.push v x) k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨w,now,rest⟩ := returned run
  exact (tail w (Host.pushedAny now)).run b rest

private theorem Kept.skip {m : Result α} {k : α → Result β} (tail : ∀ a, Kept c Q (k a)) :
    Kept c Q (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,_,rest⟩ := returned run
  exact (tail a).run b rest
end

/-- What a value of a type has to do with the program `c`, if it carries one or a selection. -/
private def shape (c : Term) : Expr → MetaM (Option Term)
  | .const ``graph.Graph _ => return some (← `(OfGraph $c))
  | .const ``signature.System _ => return some (← `(OfSystem $c))
  | .const ``signature.Selection _ => return some (← `(OfSelection $c))
  | .app (.const ``alloc.vec.Vec _) (.app (.const ``alloc.vec.Vec _) (.const ``graph.Node _)) =>
    return some (← `(Filled $c))
  | .forallE _ _ (.const ``signature.System _) _ => return some (← `(OfEditor $c))
  | .app (.app (.const ``Prod _) a) b => do
    match ← shape c a, ← shape c b with
    | some p, some q => return some (← `(Both $p $q))
    | none, some q => return some (← `(Last $q))
    | some p, none => return some (← `(First $p))
    | none, none => return none
  | _ => return none

/-- Open every pair that a call returns. -/
local macro "keep_intro" : tactic => `(tactic|
  repeat first
  | (with_reducible apply from_both)
  | (with_reducible apply from_last)
  | (with_reducible apply from_first)
  | (with_reducible apply from_any)
  | (with_reducible intro))

/-- A value that is handed on is as it should be. -/
local macro "keep_same" : tactic => `(tactic|
  repeat' first
  | assumption
  | (with_reducible apply to_both)
  | (with_reducible apply to_last)
  | (with_reducible apply to_first)
  | exact added (by assumption) (by assumption)
  | exact edited (by assumption) _
  | (with_reducible refine chosen ?_; dsimp only)
  | (intro _; assumption))

/-- Split the first call off and say what its result has to do with the program. -/
local elab "keep_cut" : tactic => Tactic.withMainContext do
  let goal ← instantiateMVars (← Tactic.getMainTarget)
  unless goal.isAppOfArity ``Kept 4 do throwError "no goal of this kind"
  let call := goal.appArg!
  let first ← if call.isAppOfArity ``Aeneas.Std.bind 4 then pure (call.getArg! 2)
    else if call.isAppOfArity ``Bind.bind 6 then pure (call.getArg! 4) else throwError "no call"
  let type ← instantiateMVars (← inferType first)
  let some p ← shape (← Term.exprToSyntax (goal.getArg! 1)) type.appArg! | throwError "no carrier"
  Tactic.evalTactic (← `(tactic| refine Kept.step (P := $p) ?_ ?_))

/-- One step through the body of a function. -/
local macro "keep_step" : tactic => `(tactic|
  first
  | (with_reducible_and_instances apply Kept.ok; keep_same; done)
  | (with_reducible_and_instances exact Kept.fail _)
  | (with_reducible_and_instances apply Kept.push; keep_intro)
  | (keep_cut; rotate_left; keep_intro)
  | (with_reducible_and_instances apply Kept.skip; keep_intro)
  | simp only [SourceScheduledReadings.opened]
  | split
  | dsimp only)

/-- Walk through the whole body with the lemmas for the calls inside it. -/
local syntax "keep_walk" "[" term,* "]" : tactic
macro_rules
  | `(tactic| keep_walk [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      $[| (with_reducible_and_instances apply $ts <;> keep_same <;> done)]*
      | keep_step)

/-- What the arguments and the result of a function have to do with the program `c`, if the
function passes a program or a selection on. -/
private def shapes (c : Term) (n : Name) : MetaM (Option (Array (Option Term) × Term)) := do
  unless (`katlang_kernel).isPrefixOf n do return none
  let some info := (← getEnv).find? n | return none
  forallTelescope info.type fun xs r => do
    unless r.isAppOfArity ``Aeneas.Std.Result 1 do return none
    let some p ← shape c r.appArg! | return none
    return some (← xs.mapM fun x => do shape c (← inferType x),p)

/-- The constants in the value of a function, also behind the parts that Lean splits off. -/
private def calls (env : Environment) : Nat → Name → Array Name
  | 0, _ => #[]
  | .succ k, n => match (env.find? n).bind (·.value?) with
    | none => #[]
    | some v => v.getUsedConstants.flatMap fun m =>
      if m.isInternalDetail || m == n ++ `mutual then calls env k m else #[m]

private def lemmaOf (n : Name) : Ident :=
  mkIdent (`Keep ++ .mkSimple ("_".intercalate (n.components.tail.map (·.toString false))))

private def known (env : Environment) (n : Name) : Bool :=
  env.contains (mkPrivateName env (`RustM4.Configured.SourceEntering ++ (lemmaOf n).getId))

/-- The functions below `n` that pass something on, each after those that it calls. -/
private def below : Nat → Name → StateRefT (Array Name) MetaM Unit
  | 0, _ => pure ()
  | .succ k, n => do
    let env ← getEnv
    if known env n || (← get).contains n then return
    if (← shapes (← `(_)) n).isNone then return
    for m in calls env 4 n do
      unless m == n do below k m
    modify (·.push n)

/-- Is the function a loop of the extraction? -/
private def loops (n : Name) : CoreM Bool := do
  try
    discard (realizeGlobalConstNoOverloadCore (n ++ `fixpoint_induct))
    return true
  catch _ => return false

/-- Which arguments of a loop stay the same in every round. -/
private def steady (n : Name) (size : Nat) : MetaM (Array Bool) := do
  let info ← getConstInfo (n ++ `fixpoint_induct)
  forallTelescope info.type fun xs r => do
    let some m := xs.findIdx? (· == r.getAppFn) | throwError "no motive for {n}"
    let old := xs.extract 0 m
    lambdaTelescope r.appArg! fun _ body => do
      let args := body.getAppArgs
      return (Array.range size).map fun i => match args[i]? with
        | some a => old.contains a
        | none => false

/-- The theorem about one function. -/
private def keep (n : Name) : CommandElabM Unit := do
  let c := mkIdent `c
  let some (marks,p) ← liftTermElabM (shapes c n) | throwError "{n} passes nothing on"
  let env ← getEnv
  let parts := (calls env 4 n).filter fun m => m != n && known env m
  let parts := (parts.foldl (fun (ps : Array Name) m => if ps.contains m then ps else ps.push m) #[]).map lemmaOf
  let all := marks.mapIdx fun j q => (mkIdent (.mkSimple s!"x{j}"),mkIdent (.mkSimple s!"h{j}"),q)
  let given := fun (zs : Array (Ident × Ident × Option Term)) =>
    zs.filterMap fun (x,h,q) => q.map fun q => (x,h,q)
  let under := fun (zs : Array (Ident × Ident × Option Term)) (goal : Term) =>
    (given zs).foldrM (fun (x,_,q) goal => `(∀ _ : $q $x, $goal)) goal
  let xs := all.map (·.1)
  let f := mkIdent (`_root_ ++ n)
  let thm := lemmaOf n
  if ← liftCoreM (loops n) then
    let still ← liftTermElabM (steady n marks.size)
    let ys := (all.zip still).filterMap fun (x,s) => if s then some x else none
    let zs := (all.zip still).filterMap fun (x,s) => if s then none else some x
    let yn := ys.map (·.1)
    let zn := zs.map (·.1)
    let yh := (given ys).map (·.2.1)
    let zh := (given zs).map (·.2.1)
    let induct := mkIdent (`_root_ ++ n ++ `fixpoint_induct)
    let goal ← under ys (← under zs (← `(Kept $c $p ($f $xs*))))
    let motive ← under zs (← `(Returns $p (go $zn*)))
    let held ← under zs (← `(Kept $c $p (go $zn*)))
    elabCommand (← `(private theorem $thm ($c : graph.Graph) : ∀ $yn* $zn*, $goal := by
      intro $yn* $zn* $yh* $zh*
      refine ⟨?_⟩
      revert $zn*
      refine $induct:ident $yn* (motive := fun go => ∀ $zn*, $motive) ?_ ?_
      · frame_admissible
      intro go run
      have ih : ∀ $zn*, $held := fun $zn* $zh* => ⟨run $zn* $zh*⟩
      intro $zn* $zh*
      refine Kept.run (c := $c) ?_
      dsimp only
      keep_walk [ih,$[$parts],*]))
  else
    let xh := (given all).map (·.2.1)
    let goal ← under all (← `(Kept $c $p ($f $xs*)))
    elabCommand (← `(private theorem $thm ($c : graph.Graph) : ∀ $xs*, $goal := by
      intro $xs* $xh*
      unfold $f:ident
      keep_walk [$[$parts],*]))

/-- Every function at or below `f` that has no lemma yet. -/
local elab "keep_tables" fs:ident* : command => do
  let ns ← fs.mapM fun f => liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let (_,all) ← liftTermElabM ((ns.forM (below 200)).run #[])
  for n in all do keep n

set_option maxHeartbeats 1000000

keep_tables katlang_kernel.signature.equations.Selection.references_loop0
  katlang_kernel.signature.equations.Selection.references_loop1

private theorem stored {g : graph.Graph} {n : graph.Node} {e}
    (run : graph.Graph.expr g n = .ok e) : n.val < g.nodes.val.length := by
  by_contra far
  have none : g.nodes.val[n.val]? = none := List.getElem?_eq_none (by omega)
  simp [graph.Graph.expr,fetch,none] at run

/-- The expressions in the order of a walk are stored. -/
private theorem walk_stored (g s f t) : ∀ p d o m,
    Returns (fun q => ∀ n ∈ q.2.1.val, n ∈ o.val ∨ n.val < g.nodes.val.length)
      (signature.roles.Selection.walk_loop p d g s f t o m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ p d o m, Returns
      (fun q => ∀ n ∈ q.2.1.val, n ∈ o.val ∨ n.val < g.nodes.val.length) (loop p d o m))
  · frame_admissible
  intro loop ih p d o m q run
  obtain ⟨⟨top,p1⟩,_,run⟩ := returned run
  cases top with
  | none => cases Result.ok_injective run; exact fun n hit => .inl hit
  | some step =>
    cases step with
    | Visit n mode =>
      obtain ⟨o1,push,run⟩ := returned run
      obtain ⟨⟨d1,p2,m1⟩,visit,run⟩ := returned run
      have here : n.val < g.nodes.val.length := by
        unfold signature.roles.Selection.visit at visit
        obtain ⟨e,read,_⟩ := returned visit
        exact stored read
      intro x hit
      rcases ih _ _ _ _ q run x hit with old | low
      · rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at old
        rcases old with old | rfl
        · exact .inl old
        · exact .inr here
      · exact .inr low
    | Children n i =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨next,_,run⟩ := returned run
      cases next with
      | none => exact ih _ _ _ _ q run
      | some =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        exact ih _ _ _ _ q run
    | Slot list i arg =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨next,_,run⟩ := returned run
      cases next with
      | none => exact ih _ _ _ _ q run
      | some =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        exact ih _ _ _ _ q run

private theorem loop_stored (g s f t i) : ∀ d m o j,
    Returns (fun q => ∀ n ∈ q.2.2.val, n ∈ o.val ∨ n.val < g.nodes.val.length)
      (signature.equations.Selection.references_loop0 d g s f t i m o j) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ d m o j, Returns
      (fun q => ∀ n ∈ q.2.2.val, n ∈ o.val ∨ n.val < g.nodes.val.length) (loop d m o j))
  · frame_admissible
  intro loop ih d m o j q run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨next,_,run⟩ := returned run
  cases next with
  | none => cases Result.ok_injective run; exact fun n hit => .inl hit
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_⟩,walk,run⟩ := returned run
    unfold signature.roles.Selection.walk at walk
    obtain ⟨_,_,walk⟩ := returned walk
    obtain ⟨_,_,walk⟩ := returned walk
    intro n hit
    rcases ih _ _ _ _ q run n hit with old | low
    · exact walk_stored g _ _ _ _ _ _ _ _ walk n old
    · exact .inr low

private theorem entered {v : alloc.vec.Vec (alloc.vec.Vec graph.Node)} {o : alloc.vec.Vec graph.Node}
    (i : Usize) (old : Filled c v) (new : ∀ n ∈ o.val, n.val < c.nodes.val.length) (b : Option (alloc.vec.Vec graph.Node))
    (one : b = none ∨ b = some o) : Filled c ⟨v.slice.set_opt i b⟩ := by
  intro x mem
  rcases one with rfl | rfl
  · rw [RustM3.Slots.untouched] at mem
    exact old x mem
  · have mem : x ∈ (RustM3.write v i o).val := mem
    rw [RustM3.write_val] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · exact old x mem
    · exact new

private theorem Keep.signature_equations_Selection_references (c : graph.Graph) : ∀ x0 x1 x2 x3 x4 x5 x6,
    OfSelection c x0 → OfGraph c x1 → Kept c (First (OfSelection c))
      (signature.equations.Selection.references x0 x1 x2 x3 x4 x5 x6) := by
  intro d g s f t i m old same
  refine ⟨fun q run => ?_⟩
  unfold signature.equations.Selection.references at run
  obtain ⟨b,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact old
  obtain ⟨⟨d1,m1,o⟩,walk,run⟩ := returned run
  have new : ∀ n ∈ o.val, n.val < c.nodes.val.length := by
    intro n hit
    rcases loop_stored g s f t i _ _ _ _ _ walk n hit with old | low
    · simp at old
    · rwa [← same.1]
  have kept : Filled c d1.system.rows :=
    (Keep.signature_equations_Selection_references_loop0 c _ _ _ _ _ _ _ _ _ same old).run _ walk
  obtain ⟨k,_,run⟩ := returned run
  cases k with
  | none =>
    obtain ⟨⟨_,_⟩,open_,run⟩ := returned run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective open_)
    obtain ⟨⟨o1,_⟩,edit,run⟩ := returned run
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective ((RustM3.update _ _).symm.trans edit))
    cases o1 with
    | none => cases Result.ok_injective run; exact entered i kept new none (.inl rfl)
    | some => cases Result.ok_injective run; exact entered i kept new _ (.inr rfl)
  | some k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨s1,loop,run⟩ := returned run
    have kept : Filled c s1.rows :=
      (Keep.signature_equations_Selection_references_loop1 c _ _ _ _ kept).run _ loop
    obtain ⟨⟨_,_⟩,open_,run⟩ := returned run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective open_)
    obtain ⟨⟨o1,_⟩,edit,run⟩ := returned run
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective ((RustM3.update _ _).symm.trans edit))
    cases o1 with
    | none => cases Result.ok_injective run; exact entered i kept new none (.inl rfl)
    | some => cases Result.ok_injective run; exact entered i kept new _ (.inr rfl)

keep_tables katlang_kernel.signature.complete

/-- A selection keeps the tables of its program and records stored expressions only. -/
theorem selection_same {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
    {t : overlay.Map} {a b : signature.Selection} {m n : budget.Meter}
    (run : signature.complete g s f t a m = .ok (h,b,n)) (blank : a.system.rows.val = []) :
    h.nodes = g.nodes ∧ h.rows = g.rows ∧ h.links = g.links ∧
      ∀ v ∈ b.system.rows.val, ∀ n ∈ v.val, n.val < g.nodes.val.length := by
  have fit : OfSelection g a := by
    intro v mem
    rw [blank] at mem
    cases mem
  have all := (Keep.signature_complete g _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ fit).run _ run
  exact ⟨all.1.1,all.1.2.1,all.1.2.2,all.2⟩

end RustM4.Configured.SourceEntering
