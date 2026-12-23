import Relations.Storage
import Relations.Notices

/-! A diagnostic is about text or recovered syntax. A report that quotes
a node or a pattern list names its denotation in the same document. No
well-formed report can hide an arena handle in the plain-payload case. -/

namespace RustM3.Storage

open Aeneas.Std katlang_kernel diagnostics

def Plain : Problem → Prop
  | .BadOpen _ | .DetachedSpread _ | .Unreachable .. | .AssignmentCount .. | .BranchArity .. => False
  | _ => True

inductive Detail where
  | simple (p : Problem) (plain : Plain p)
  | badOpen (e : Syntax.Expression)
  | detached (operand : Syntax.Form)
  | arity (id : source.Span) (reference expected branch actual : Nat) (out : Bool)
  | unreachable (atName : source.Span) (patterns : List Syntax.Pattern) (line : Nat)
  | count (targets : List Syntax.Pattern) (fixed : Nat) (collects : Bool) (actual : Nat)

structure Message where
  detail : Detail
  location : Option source.Span
  severity : Severity

def isError (m : Message) : Bool := match m.severity with
  | .Error => true
  | .Warning => false

inductive Refers (t : raw.Tree) : Problem → Detail → Prop where
  | plain {p} (h : Plain p) : Refers t p (.simple p h)
  | bad {n e} : Reads t (.node n) (.term e) → Refers t (.BadOpen n) (.badOpen e)
  | detached {n e} : Reads t (.node n) (.term e) → Refers t (.DetachedSpread n) (.detached e.form)
  | arity {id out} {r b x y : Usize} :
    Refers t (.BranchArity id r x b y out) (.arity id r.val x.val b.val y.val out)
  | unreachable {s p ps} {i : Usize} :
    Reads t (.level p) (.patterns ps) → Refers t (.Unreachable s p i) (.unreachable s ps i.val)
  | count {p ps b} {i n : Usize} :
    Reads t (.level p) (.patterns ps) → Refers t (.AssignmentCount p i b n) (.count ps i.val b n.val)

inductive ReportOf (t : raw.Tree) : Diagnostic → Message → Prop where
  | recorded {p loc sev detail} :
    Refers t p detail → ReportOf t ⟨.Syntax p,loc,sev⟩ ⟨detail,loc,sev⟩

def History (doc : raw.Document) (lexed : List Diagnostic)
    (reports : List Message) (capacity : Nat) : Prop :=
  ∃ actual, List.Forall₂ (ReportOf doc.tree) actual reports ∧
    Retains doc.diagnostics (lexed ++ actual) capacity

def Corresponds (doc : raw.Document) (root : Option Syntax.Scope) : Prop :=
  match doc.root,root with
  | some id,some s => Reads doc.tree (.body id) (.scope s)
  | none,none => True
  | _,_ => False

end RustM3.Storage
