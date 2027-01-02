import Proofs.M4.SourceClauseArrivalSeats

/-! A lower charge for clean parser paths, with the same physical
footprint, reader clock, tree invariant and pending open reserves as
ParserRoom.Meter. Ordinary list writes have their own destinations, so
only a target must fund a normalization. The target can defer 123 units
to its own expression. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

/-- A target is always the topmost action when it is on the stack. -/
def Quiet (xs : List Action) := ∀ l, Action.Body (.Target l) ∉ xs

def fee : Action → Nat
  | .Pattern task =>
    match task with
    | .Atom _ | .Close .. => 13
    | .More _ | .Meta .. => 0
  | .Expr step =>
    match step with
    | .List .. => 34
    | .More .. => 2
    | .Expression _ | .Unary | .Primary => 32
    | .Body .. => 6
    | .Binary .. | .Brackets .. | .Negate _ => 1
    | .Retired .. => 3
    | .Compare .. => 2
    | .Operators _ | .Power | .Postfix => 0
  | .Body step =>
    match step with
    | .Scope _ => 0
    | .Head _ => 48
    | .Property .. | .Clause _ | .Assignment _ => 10
    | .Target _ => 167
    | .More _ => 258
  | .Exit => 0

/-- Only the two list continuations may add to a retained buffer. -/
def added : Action → Nat
  | .Expr (.More ..) | .Body (.More _) => 1
  | _ => 0

def total (a : raw.Tree) (xs : List Action) := load a (keys xs) + (xs.map fee).sum

theorem cons (a x xs) (empty : key x = []) : total a (x :: xs) = total a xs + fee x := by
  simp only [total,keys,List.flatMap_cons,empty,List.nil_append,List.map_cons,List.sum_cons]
  omega

theorem billing (a x xs i) (one : key x = [i]) :
    total a (x :: xs) = total a xs + 256 * width a i + fee x := by
  simp only [total,keys,List.flatMap_cons,one,List.singleton_append,Meter.charge,
    List.map_cons,List.sum_cons]
  omega

def Balance (a : raw.Tree) (xs : List Action) (b : raw.Tree) (ys : List Action) (i : Nat) :=
  Valid a (keys xs) → Quiet xs → Valid b (keys ys) ∧ Quiet ys ∧ total b ys ≤ total a xs + i

def Flow (a : raw.Tree) (s : parser.Stack) (b : raw.Tree) (u : parser.Stack) (i : Nat) :=
  ∀ xs, Machine.Pending s xs → ∃ ys, Machine.Pending u ys ∧ Balance a xs b ys i

theorem spent (h : Spent a b i) (s) : Flow a s b s i := by
  intro xs stack
  refine ⟨xs,stack,fun valid quiet => ?_⟩
  obtain ⟨ok,cost⟩ := h _ valid
  exact ⟨ok,quiet,by unfold total; omega⟩

theorem Flow.refl (a s) : Flow a s a s 0 := spent (Meter.Spent.refl a) s

theorem Flow.trans {z} (ab : Flow a s b u i) (bc : Flow b u c z j) : Flow a s c z (i+j) := by
  intro xs stack
  obtain ⟨ys,mid,one⟩ := ab xs stack
  obtain ⟨zs,after,two⟩ := bc ys mid
  refine ⟨zs,after,fun valid quiet => ?_⟩
  obtain ⟨ok,safe,left⟩ := one valid quiet
  obtain ⟨post,done,right⟩ := two ok safe
  exact ⟨post,done,by omega⟩

theorem Flow.raise (h : Flow a s b u i) (bound : i ≤ j) : Flow a s b u j := by
  intro xs stack
  obtain ⟨ys,next,step⟩ := h xs stack
  exact ⟨ys,next,fun v q => (step v q).imp_right (.imp_right fun _ => by omega)⟩

theorem Flow.plan (a : raw.Tree) (call : parser.Stack.push s x = .ok u)
    (none : key x = []) : Flow a s a u (fee x) := by
  intro xs stack
  refine ⟨_,Targets.pushed stack call,fun valid quiet => ?_⟩
  rw [cons _ _ _ none]
  simp only [keys,List.flatMap_cons,none,List.nil_append] at valid ⊢
  refine ⟨valid,fun l h => ?_,le_rfl⟩
  rcases List.mem_cons.mp h with rfl | old
  · cases none
  exact quiet _ old

open Targets.Pass (View)

abbrev Work (a : raw.Tree) (s : parser.Stack) (i : Nat) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Flow a s (View.tree a p) (View.stack s p) i) m

open declarations

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Work p.tree p.stack 0 (f j p text dest)

abbrev Additional (r : reader.Reader) (a : raw.Tree) (s : parser.Stack)
    (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => ∀ {w}, Journal.OnTape w (stamp r) →
    ∃ i, Flow a s (ParserRoom.Safe.assembled out).tree (ParserRoom.Safe.assembled out).stack i ∧
      13 * clock r + i ≤ 13 * clock (ParserRoom.Safe.assembled out).input) m

section
open Lean

/-- Recheck the existing tree and stack calculations under the changed
fees. Keep every theorem about the original tree charges intact. -/
private def redirect (env : Environment) (n : Name) : Option Name := do
  let src := `RustM4.ParserRoom.Meter
  let dst := `RustM4.Configured.SourceClauseArrival.Gauge
  let user := privateToUserName n
  guard (src.isPrefixOf user)
  if user == ``Meter.Spent.flow then return ``spent
  let key := user.replacePrefix src dst
  if env.contains key || user == ``Meter.bindings then return key
  let some (.thmInfo info) := env.find? n | none
  guard (info.type.getUsedConstants.any fun c =>
    [``Meter.Flow, ``Meter.Work, ``Meter.Checks].contains c)
  if isPrivateName n then return mkPrivateName env key
  return key

private def specialize (env : Environment) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const n us => (redirect env n).map fun key => .const key us
    | _ => none

def replay : Nat → Name → CoreM Unit
  | 0, n => throwError "parser proof dependencies too deep at {n}"
  | .succ depth, n => do
    let env ← getEnv
    let some key := redirect env n | return
    if env.contains key then return
    let .thmInfo info ← getConstInfo n | throwError "expected a parser lemma at {n}"
    for dep in info.value.getUsedConstants do
      replay depth dep
    addDecl (.thmDecl {
      «name» := key
      levelParams := info.levelParams
      type := specialize env info.type
      value := specialize env info.value })

end

set_option maxHeartbeats 6000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``Meter.expression,``Meter.plan,``Meter.schedule,``Meter.entered,
        ``Meter.close_body,``Meter.close_brackets,``Meter.retired,``Meter.binary,``Meter.negate,
        ``Meter.operand,
          ``Meter.checked_targets,``Meter.dot,``Meter.postfix_spread,``Meter.reject_grace,
          ``Meter.identifier,``Meter.leading_star,``Meter.prefix_not,``Meter.delimited,
          ``Meter.arguments,``Meter.unexpected,``Meter.junk,``Meter.recover_operand,
          ``Meter.after_token,``Meter.placeholder,``Meter.consume,``Meter.assignment_target,
          ``Meter.bindings,``Meter.finish_assignment,``Meter.finish_clause,``Meter.property,
          ``Meter.find_family,``Meter.output_marker,``Meter.signature,``Meter.reserved_literal,
          ``Meter.atom_cost,``Meter.unmoved_atom,``Meter.close_pattern,``Meter.pattern_item,
          ``Meter.expr,``Meter.body_step,``Meter.queue,``Meter.increase,
          ``Meter.sequence,``Meter.done,``Meter.impossible,``Meter.discard,
          ``Meter.reserve_rows,``Meter.reserve_patterns,``Meter.append_pattern,``Meter.update_pattern,
          ``Meter.new_body,``Meter.scope] do
      replay 64 n

end RustM4.Configured.SourceClauseArrival.Gauge
