import Proofs.M4.SourceClauseArrivalResults

/-! Lift the ballot lemma through equation analysis. Every result carrying a graph
preserves the expansion equations. -/

open Lean Elab Command Meta

namespace RustM4.Configured.SourceClauseArrival.Nesting.Selection

open Aeneas.Std katlang_kernel Access Access.Root SourceSelecting

private abbrev Base := Unit

variable {α β : Type} {c : Base}

@[reducible] private def OfGraph (_ : Base) (h : graph.Graph) := Sound h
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

/-- Every result of `r` is as `P` says. -/
private structure Kept (c : Base) (P : α → Prop) (r : Result α) : Prop where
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

private theorem Kept.skip {m : Result α} {k : α → Result β} (tail : ∀ a, Kept c Q (k a)) :
    Kept c Q (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,_,rest⟩ := returned run
  exact (tail a).run b rest
end

/-- What a value of a type has to do with the program `c`, if it carries one or a pair containing one. -/
private def shape (c : Term) : Expr → MetaM (Option Term)
  | .const ``graph.Graph _ => return some (← `(OfGraph $c))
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
  | (with_reducible apply to_first)
  | (with_reducible apply to_last)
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
function passes a graph on. -/
private def shapes (c : Term) (n : Name) : MetaM (Option (Array (Option Term) × Term)) := do
  unless (`katlang_kernel).isPrefixOf n do return none
  let some info := (← getEnv).find? n | return none
  forallTelescope info.type fun xs r => do
    unless r.isAppOfArity ``Aeneas.Std.Result 1 do return none
    let some p ← shape c r.appArg! | return none
    return some (← xs.mapM fun x => do
      let t ← inferType x
      shape c t,p)

private abbrev calls := (prior% SourceEnteringSelection Configured.SourceEntering.calls)
private abbrev lemmaOf := (prior% SourceEnteringSelection Configured.SourceEntering.lemmaOf)
private abbrev loops := (prior% SourceEnteringSelection Configured.SourceEntering.loops)
private abbrev steady := (prior% SourceEnteringSelection Configured.SourceEntering.steady)

private def known (env : Environment) (n : Name) : Bool :=
  env.contains (mkPrivateName env (`RustM4.Configured.SourceClauseArrival.Nesting.Selection ++ (lemmaOf n).getId))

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
    elabCommand (← `(private theorem $thm ($c : Base) : ∀ $yn* $zn*, $goal := by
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
    elabCommand (← `(private theorem $thm ($c : Base) : ∀ $xs*, $goal := by
      intro $xs* $xh*
      unfold $f:ident
      keep_walk [$[$parts],*]))

/-- Every function at or below `f` that has no lemma yet. -/
local elab "keep_tables" fs:ident* : command => do
  let ns ← fs.mapM fun f => liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let (_,all) ← liftTermElabM ((ns.forM (below 200)).run #[])
  for n in all do keep n

private theorem Keep.signature_equations_Ballot_result (c : Base) : ∀ b g y, OfGraph c g →
    Kept c (Last (First (OfGraph c))) (signature.equations.Ballot.result b g y) := by
  rintro b g y ⟨_,r⟩
  refine ⟨?_⟩
  rintro ⟨_,_,_⟩ call
  obtain ⟨_,next,_⟩ := r.ballot call
  exact ⟨_,next⟩

keep_tables katlang_kernel.signature.equations.System.analyze

theorem equations {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
    {a b : signature.System} {m n : budget.Meter} (ok : Sound g)
    (run : signature.equations.System.analyze a g s f m = .ok (b,h,n)) : Sound h :=
  (Keep.signature_equations_System_analyze () _ _ _ _ _ ok).run _ run

end RustM4.Configured.SourceClauseArrival.Nesting.Selection
