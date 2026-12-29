import Relations.M4.HostTree
import Relations.M4.HostContexts

/-! What the canonical model says about the program that a stored
submission stands for. The incoming check accepts it and the
identification returns it unchanged. The verdict is the first violation in
the canonical order: tokens, declarations, repeated names and rules. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel

/-- A canonical program for a stored submission, with the labels that the
canonical model prints. -/
structure Image (g : graph.Graph) (acc : List host.Access) (l : Admit.Labels)
    (e : host.Entry) (stage : Admit.Stage) : Prop where
  program : Program g acc l.word e stage
  labels : Renders g acc l

/-- A clause head of the canonical tree can hold this pattern. -/
def Clausal (p : graph.Pattern) : Prop :=
  match p.kind with
  | .Unpack _ => False
  | .Bind b => b.mode ≠ .Meta
  | .Number n => ∃ i, Heads.Integer n i
  | _ => True

/-- What a canonical tree can state. A name is Unicode text, a number is an
integer, a parameter list holds no literal, and a clause head holds no
unpacking and no `meta` binder. Apart from the names only the parts count
that the submission reaches. -/
structure Statable (g : graph.Graph) (d : ParentGraph.Network) (root : Structural.Part) : Prop where
  names : ∀ n : graph.Name, n.val < g.names.words.val.length → ∃ s, Heads.readsText g n s
  numbers : ∀ (n : graph.Node) v x, ParentGraph.Reached d root (.Expr n) →
    g.nodes.val[n.val]? = some v → v.term = .Number x → ∃ i, Heads.Integer x i
  lists : ∀ (i : graph.Instance) a w ps xs, ParentGraph.Reached d root (.Body i) →
    g.bodies.val[i.val]? = some a → HostRules.signed a.kind = some w →
    g.patterns.val[a.parameters.val]? = some ps → HeadRules.Unfold g true ps.val xs →
    ∀ x ∈ xs, HeadRules.literal x.pattern = false
  heads : ∀ (i : graph.Instance) a arm ps xs, ParentGraph.Reached d root (.Body i) →
    g.bodies.val[i.val]? = some a → a.kind = .Family → arm ∈ a.arms.val →
    g.patterns.val[arm.patterns.val]? = some ps → HeadRules.Unfold g true ps.val xs →
    ∀ x ∈ xs, Clausal x.pattern

/-- The submission stays in the domain of the canonical model. -/
def Representable (g : graph.Graph) (e : host.Entry) : Prop :=
  ∀ d, Admit.Walk.Table g d → Admit.start e ∈ d.nodes → Statable g d (Admit.start e)

/-- A run of the canonical program for this verdict. An admitted program
runs as it was received. A refused one ends with the error of its violation
and never starts. -/
def Runs (l : Admit.Labels) (g : graph.Graph) (v : admission.Verdict) (e : KatLang.Expr) : Prop :=
  ∀ (α : Type) (run : KatLang.Expr → KatLang.EvalM α),
    (v = .Admitted → KatLang.withAdmittedProgram e run = run e) ∧
    ∀ f, v = .Refused f → ∃ w, Admit.means l g f.violation = some w ∧
      ∀ state, (KatLang.withAdmittedProgram e run).runState state = (.error w.toError,state)

structure Judged (l : Admit.Labels) (g : graph.Graph) (v : admission.Verdict)
    (stage : Admit.Stage) : Prop where
  incoming : KatLang.checkIncomingProgram (Admit.submitted stage) = .ok ()
  identified : (KatLang.identifyPropertyExpr (Admit.submitted stage)).run' 0 = Admit.submitted stage
  outcome : Admit.Follows l g v (Admit.tested stage)
  runs : ∀ e, stage = .program e → Runs l g v e

/-- Each stored algorithm that the submission reaches has an identity of
its own. -/
def Distinct (g : graph.Graph) (e : host.Entry) : Prop :=
  ∀ d xs, Admit.Walk.Table g d → Admit.start e ∈ d.nodes →
    ParentGraph.Tour d [] [Admit.start e] xs → (Admit.Walk.stamps g xs).Nodup

/-- A number that the graph stores in an expression or in a clause head. -/
def Numeral (g : graph.Graph) (x : graph.Number) : Prop :=
  (∃ v ∈ g.nodes.val, v.term = .Number x) ∨
    ∃ ps ∈ g.patterns.val, ∃ p ∈ ps.val, p.kind = .Number x

/-- The graph stores equal integers in one form. A written declaration keeps
the record of a number, so `1` and `1.0` are two written forms. The canonical
model writes both as the integer one. -/
def Plain (g : graph.Graph) : Prop :=
  ∀ x y i, Numeral g x → Numeral g y → Heads.Integer x i → Heads.Integer y i → x = y

/-- The three written comparisons used by declaration admission. A target
view keeps the identity of a nested block. Its wiring is checked separately.
Neither an equality of rendered strings nor a numeric projection is needed
for these laws of the canonical types. -/
structure StructuralAgreement : Prop where
  expressions : ∀ e f : KatLang.Expr,
    KatLang.aliasTargetsAgree e f = true ↔ e.writtenTargetView = f.writtenTargetView
  parameters : ∀ ps qs : List KatLang.ParameterPattern,
    KatLang.parameterPatternListsAgree ps qs = true ↔ ps = qs
  heads : ∀ p q : KatLang.Pattern, KatLang.clausePatternsAgree p q = true ↔ p = q

end RustM4.HostTree
