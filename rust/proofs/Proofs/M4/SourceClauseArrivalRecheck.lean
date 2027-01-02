import Proofs.M4.SourceClauseArrivalBuffers

/-! Use the existing checked scheduling proofs again with a fixed
upper bound on the live rows. Edits to the other tables now explicitly
preserve the bundle table. -/

namespace RustM4.Configured.SourceClauseArrival.Buffers

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList (fields stored buffers Owned Spare Fresh Rests State Outputs Based encloses
  Ready plain done refused then_known then_skip then_scope then_drop)
open ParserRoom.Meter (width reserve)

variable {u : Nat} {a b : raw.Tree} {s : parser.Stack} {ks : List raw.Bundle}
  {xs : List Action} {p : Parser}

local macro "same_tables" : tactic => `(tactic| repeat' first
  | exact done ⟨⟨rfl,le_rfl,(SourceOwnedList.Edit.refl _).nodes⟩,rfl⟩
  | with_reducible exact SourceOwnedList.refused
  | with_reducible refine then_drop fun _ _ => ?_
  | with_reducible refine then_skip fun _ => ?_
  | (with_reducible intro)
  | split
  | simp only [Access.Placement.Pass.uncurryPair])

theorem parameters : Returns (fun r => Edit a r.2) (raw.Tree.parameters a) := by
  unfold raw.Tree.parameters
  same_tables

theorem push_pattern {i x} : Returns (Edit a) (raw.Tree.push_pattern a i x) := by
  unfold raw.Tree.push_pattern
  same_tables

theorem rebind {i j x} : Returns (Edit a) (raw.Tree.rebind a i j x) := by
  unfold raw.Tree.rebind
  same_tables

theorem chain : Returns (fun r => Edit a r.2) (raw.Tree.chain a) := by
  unfold raw.Tree.chain
  same_tables

theorem link {i op n} : Returns (Edit a) (raw.Tree.link a i op n) := by
  unfold raw.Tree.link
  same_tables

theorem declare {i d} : Returns (Edit a) (raw.Tree.declare a i d) := by
  intro b call
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some scope =>
    rw [hit] at call
    obtain ⟨v,_,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨⟨?_,le_rfl,(SourceOwnedList.Edit.refl a).nodes⟩,rfl⟩
    change (write a.bodies i {scope with declarations := v}).val.map fields = _
    obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    rw [write_val,List.map_set]
    change (a.bodies.val.map fields).set i.val (fields a.bodies.val[i.val]) = _
    rw [←List.getElem_map fields (h := by simpa using low),List.set_getElem_self]

theorem push_expr {x : raw.Expr} (h : Held u a s ks xs) (ready : Ready a ks xs x.form) :
    Returns (fun r => Held u r.2 s ks xs) (raw.Tree.push_expr a x) := by
  unfold raw.Tree.push_expr
  refine then_known (Q := fun w => w.val = a.nodes.val ++ [x]) (fun _ => Host.pushedAny) ?_
  refine fun w nodes => done ⟨h.frames,h.owned.change rfl le_rfl fun e mem => ?_,h.limit⟩
  change e ∈ w.val at mem
  rw [nodes] at mem
  rcases List.mem_append.mp mem with old | last
  · exact h.owned.spare e old
  cases List.mem_singleton.mp last
  exact ready

section
open Lean

/-- Edits keep the bundle table. For the other rules, fix the
allowance while walking the proof. Only the two More steps raise it. -/
private def target (env : Environment) (n : Name) : Option (Name × Bool) := do
  let src := `RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
  let dst := `RustM4.Configured.SourceClauseArrival.Buffers
  let user := privateToUserName n
  guard (src.isPrefixOf user)
  let key := user.replacePrefix src dst
  if [``SourceOwnedList.Held,``SourceOwnedList.Leaves,``SourceOwnedList.Stays].contains n then
    return (key,true)
  if n == ``SourceOwnedList.Edit then return (key,false)
  let some info := env.find? n | none
  guard (info matches .thmInfo _ | .defnInfo _)
  let deps := info.type.getUsedConstants
  let indexed := deps.any fun c =>
    [``SourceOwnedList.Held,``SourceOwnedList.Leaves,``SourceOwnedList.Stays].contains c
  guard (indexed || deps.contains ``SourceOwnedList.Edit)
  if isPrivateName n && key.isInternal then return (mkPrivateName env key,indexed)
  return (key,indexed)

private def convert (env : Environment) (idx : Bool) (x : Lean.Expr) : Lean.Expr :=
  let v := mkFVar ⟨`allowance⟩
  let e := x.replace fun
    | .const n us => (target env n).map fun (key,needs) =>
        if needs then mkApp (mkConst key us) v else mkConst key us
    | _ => none
  if idx then e.abstract #[v] else e

def checkRule : Nat → Name → CoreM Unit
  | 0,n => throwError "ownership proof dependencies too deep at {n}"
  | .succ depth,n => do
    let env ← getEnv
    let some (key,idx) := target env n | return
    if env.contains key then return
    let info ← getConstInfo n
    let val ← match info with
      | .thmInfo thm => pure thm.value
      | .defnInfo aux => pure aux.value
      | _ => throwError "expected a body at {n}"
    for dep in val.getUsedConstants do
      checkRule depth dep
    let t := convert env idx info.type
    let e := convert env idx val
    let type := if idx then mkForall `u .implicit (mkConst ``Nat) t else t
    let value := if idx then mkLambda `u .implicit (mkConst ``Nat) e else e
    match info with
    | .thmInfo thm => addDecl (.thmDecl { thm with «name» := key, type, value })
    | .defnInfo aux => addDecl (.defnDecl { aux with «name» := key, type, value, all := [key] })
    | _ => throwError "unexpected declaration at {n}"

end

set_option maxHeartbeats 6000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let own := `RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
    for n in [``SourceOwnedList.last,``SourceOwnedList.emit,``SourceOwnedList.group,``SourceOwnedList.then_emit,
        ``SourceOwnedList.assignment,``SourceOwnedList.finish_assignment,
        ``SourceOwnedList.finish_clause,``SourceOwnedList.named,
        ``SourceOwnedList.finish_head,``SourceOwnedList.property,``SourceOwnedList.complete_groups,
        ``SourceOwnedList.begin_open,``SourceOwnedList.yield_node] do
      checkRule 64 n
    for n in [`primary,`operators,`begin_expression,`binary,`comparison,`negate,`power,
        `unary,`chained,`close_brackets,`then_spare] do
      checkRule 64 (Lean.mkPrivateNameCore `Proofs.M4.SourceOwnedListExpressions (own ++ n))

end RustM4.Configured.SourceClauseArrival.Buffers
