import Proofs.M4.SourceScheduledReadingsLimit
import Proofs.M4.Edits

/-! A settlement records the owner of every parameter that a name selects, and
that owner is a stored body. One lemma for each function of the settlement
says so. The lemmas are stated and proved by two commands. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

/-- What it means that a value names only owners among the first `B` bodies. -/
class Signs (α : Type) where
  signs : Nat → α → Prop

def Good {α : Type} [Signs α] (B : Nat) (x : α) : Prop := Signs.signs B x

/-- Most values name no owner. -/
instance (priority := low) plainSigns {α : Type} : Signs α := ⟨fun _ _ => True⟩

instance : Signs «structure».Resolution := ⟨fun B r => match r with
  | .Parameter o => o.val < B
  | _ => True⟩

instance : Signs (Option «structure».Resolution) := ⟨fun B o => match o with
  | some r => Good B r
  | none => True⟩

instance : Signs (Option scope.Declaration) := ⟨fun B o => match o with
  | some (.Parameter o _) => o.val < B
  | _ => True⟩

instance : Signs «structure».Reference := ⟨fun B r => Good B r.resolution⟩

instance : Signs «structure».opens.Answer := ⟨fun B a => Good B a.found⟩

instance : Signs (Option «structure».opens.Answer) := ⟨fun B o => match o with
  | some a => Good B a
  | none => True⟩

instance : Signs scope.Level := ⟨fun B l => match l.parent with
  | some o => o.val < B
  | none => True⟩

instance : Signs (alloc.vec.Vec «structure».Reference) := ⟨fun B v => ∀ r ∈ v.val, Good B r⟩

instance : Signs (alloc.vec.Vec «structure».opens.Answer) := ⟨fun B v => ∀ a ∈ v.val, Good B a⟩

instance : Signs (alloc.vec.Vec scope.Level) :=
  ⟨fun B v => v.val.length ≤ B ∧ ∀ l ∈ v.val, Good B l⟩

instance : Signs (Option scope.Level) := ⟨fun B o => match o with
  | some l => Good B l
  | none => True⟩

instance : Signs (Slice scope.Level) :=
  ⟨fun B v => v.val.length ≤ B ∧ ∀ l ∈ v.val, Good B l⟩

instance : Signs (scope.Index «structure».Resolution) := ⟨fun B t => ∀ r ∈ t.entries.val, Good B r⟩

instance : Signs «structure».opens.Offers := ⟨fun B o => Good B o.answers⟩

instance : Signs «structure».Facts := ⟨fun B f => Good B f.references ∧ Good B f.offers⟩

instance : Signs «structure».solve.Changes := ⟨fun B c => Good B c.answers⟩

instance : Signs «structure».solve.Layers := ⟨fun B l => Good B l.raw ∧ Good B l.lower⟩

instance : Signs scope.Scopes := ⟨fun B s => Good B s.levels⟩

instance {α β : Type} [Signs α] [Signs β] : Signs (α × β) := ⟨fun B x => Good B x.1 ∧ Good B x.2⟩

instance {α β : Type} [Signs α] [Signs β] : Signs (α → β) :=
  ⟨fun B f => ∀ x, Good B x → Good B (f x)⟩

/-- Every value that a call returns names stored owners only. -/
structure Signing {α : Type} [Signs α] (B : Nat) (r : Result α) : Prop where
  run : Returns (Good B) r

variable {α β : Type} {B : Nat}

theorem Signing.ok [Signs α] {x : α} (h : Good B x) : Signing B (.ok x) :=
  ⟨fun y run => by cases Result.ok_injective run; exact h⟩

theorem Signing.fail [Signs α] {e : Error} : Signing (α := α) B (.fail e) :=
  ⟨fun y run => by simp at run⟩

theorem Signing.idle [Signs α] {m : Result α} (h : ∀ x : α, Good B x) : Signing B m :=
  ⟨fun y _ => h y⟩

theorem Signing.step [Signs α] [Signs β] {m : Result α} {k : α → Result β} (first : Signing B m)
    (tail : ∀ a, Good B a → Signing B (k a)) : Signing B (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a (first.run a one)).run b two

theorem Signing.skip [Signs β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, m = .ok a → Signing B (k a)) : Signing B (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a one).run b two

theorem good_answers (B : Nat) : Good B (alloc.vec.Vec.new «structure».opens.Answer) :=
  fun _ hit => absurd hit (by simp [alloc.vec.Vec.new])

/-! ## The search for side goals -/

open Lean Meta Elab Tactic in
/-- All parts of a fact. -/
private def parts : Nat → Expr → Expr → MetaM (Array (Expr × Expr))
  | 0,h,t => return #[(h,t)]
  | .succ k,h,t => do
    let u ← whnf t
    if u.isConstOf ``True then return #[]
    match u.and? with
    | some (a,b) =>
      return (← parts k (mkApp3 (mkConst ``And.left) a b h) a) ++
        (← parts k (mkApp3 (mkConst ``And.right) a b h) b)
    | none => return #[(h,u)]

open Lean Meta Elab Tactic in
/-- A proof of `t` from the facts `hs`. -/
private def prove : Nat → Array (Expr × Expr) → Expr → MetaM (Option Expr)
  | 0,_,_ => return none
  | .succ k,hs,t => do
    let t ← instantiateMVars t
    if t.isAppOfArity ``Good 4 then
      let x ← withReducible (whnf t.appArg!)
      if x.isApp && x.getAppFn.isFVar && x.getAppNumArgs == 1 then
        for (h,u) in hs do
          if u.isForall then
            let (ms,_,c) ← forallMetaBoundedTelescope u 2
            if ms.size == 2 then
              if ← isDefEq c (mkApp t.appFn! x) then
                let need ← instantiateMVars (← inferType ms[1]!)
                if let some p ← prove k hs need then
                  return some (mkApp2 h (← instantiateMVars ms[0]!) p)
    let u ← whnf t
    if u.isConstOf ``True then return some (mkConst ``True.intro)
    match u.and? with
    | some (a,b) =>
      let some p ← prove k hs a | return none
      let some q ← prove k hs b | return none
      return some (mkApp4 (mkConst ``And.intro) a b p q)
    | none =>
      for (h,v) in hs do
        if ← isDefEq v u then return some h
      if u.isForall then
        forallBoundedTelescope u (some 1) fun xs body => do
          let some x := xs[0]? | return none
          let type ← inferType x
          let more ← if ← isProp type then parts 8 x type else pure #[]
          let some p ← prove k (hs ++ more) body | return none
          return some (← mkLambdaFVars xs p)
      else return none

open Lean Meta Elab Tactic in
/-- Close a side goal with the facts about the values in scope. -/
scoped elab "good" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut hs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let type ← instantiateMVars d.type
      if type.isAppOfArity ``Good 4 then hs := hs ++ (← parts 8 d.toExpr type)
    if let some b := t.find? (·.isAppOfArity ``Good 4) then
      let bound := b.getAppArgs[2]!
      unless bound.hasLooseBVars do
        let h := mkApp (mkConst ``good_answers) bound
        hs := hs ++ (← parts 8 h (← inferType h))
    match ← prove 14 hs t with
    | some p => g.assign p; replaceMainGoal []
    | none => throwError "no fact closes this goal"

example {f : «structure».Facts} {r : «structure».Resolution} {back : «structure».Reference → «structure».Facts}
    {c : «structure».solve.Changes} {q : «structure».Reference} (h : Good B f) (k : Good B back)
    (j : Good B r) (i : Good B c) (n : Usize) :
    Good B (back {q with resolution := r},{f with settled := true},{c with kept := n},n) := by good

end RustM4.Configured.SourceScheduledReadings
