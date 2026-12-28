import Relations.M4.Host
import KatLangArityLaws

/-! Admission keeps indices until the last rendering step. Names and alias
target strings are parameters so that the structural result is independent
of a UTF-16 printer. The clause-family meta restriction has a C# and Rust
case but no corresponding constructor in KatLang.AdmissionViolation. -/

namespace RustM4.Admit

open Aeneas.Std katlang_kernel

def key : KatLang.DeclarationField → admission.Field
  | .aliasTarget .. => .AliasTarget
  | .aliasKind .. => .AliasKind
  | .aliasOpens .. => .AliasOpens
  | .aliasDeclarations .. => .AliasDeclarations
  | .declarations => .Declarations
  | .opens => .Opens
  | .kind .. => .Kind
  | .parameters => .Parameters
  | .output => .Output
  | .branches => .Branches

/-- `target` prints an alias target in a refusal of that alias. `brief` is
the short form that a declaration conflict shows. -/
structure Labels where
  word : graph.Name → KatLang.Ident
  target : graph.Node → String
  brief : graph.Node → String

def label (n : Labels) (k : Option graph.Name) : KatLang.Ident :=
  (k.map n.word).getD "conditional"

def variant : graph.Definition → KatLang.DeclarationVariant
  | .Alias .. => .alias
  | .Family => .family
  | _ => .algorithm

def field (n : Labels) (x y : graph.Definition) : admission.Field → KatLang.DeclarationField
  | .Declarations => .declarations
  | .Opens => .opens
  | .Kind => .kind (variant x) (variant y)
  | .Parameters => .parameters
  | .Output => .output
  | .Branches => .branches
  | .AliasTarget => .aliasTarget (target x) (target y)
  | .AliasKind => .aliasKind (target y) (reference x)
  | .AliasOpens => .aliasOpens (target y)
  | .AliasDeclarations => .aliasDeclarations (target y)
where
  target
    | graph.Definition.Alias id _ _ => n.brief id
    | _ => ""
  reference
    | graph.Definition.Alias _ ref _ => ref
    | _ => false

def means (n : Labels) (g : graph.Graph) : admission.Violation → Option KatLang.AdmissionViolation
  | .HostMisplaced => some .hostMisplaced
  | .HostIncoherent i => some (.hostIncoherent i.val)
  | .Declaration c => do
    let x ← g.bodies.val[c.first.val]?
    let y ← g.bodies.val[c.next.val]?
    some (.declarationConflict (field n x.kind y.kind c.field))
  | .Duplicate m => (g.members.val[m.val]?).map (fun p => .duplicateProperty (n.word p.name))
  | .SingletonSequence => some .singletonSequencePattern
  | .MultipleCollecting => some .multipleCollectingCaptures
  | .RepeatedCollecting => some .repeatedNameIncludesCollecting
  | .InvalidMeta => some .invalidMetaParameter
  | .DirectCollector => some .familyDirectCollector
  | .MetaClause => none
  | .MissingOutput => some .explicitParamsRequireOutput
  | .BranchArity k e a => some (.branchArity (label n k) e.val a.val)
  | .BranchOutput k e a => some (.branchOutputArity (label n k) e.val a.val)
  | .InvalidAlias t => some (.aliasTargetNotStaticPath (n.target t))
  | .AliasCycle _ => some .aliasCycle

def rejected (n : Labels) (g : graph.Graph) : admission.Error → Option KatLang.Error
  | .Duplicate k => some (.duplicateProperty (n.word k))
  | .MissingOutput => some .explicitParamsRequireOutput
  | .Arity k e a => some (.branchArityMismatch (label n k) e.val a.val)
  | .Output k e a => some (.branchOutputArityMismatch (label n k) e.val a.val)
  | .Illegal v => do
    let a ← means n g v
    match a.toError with
    | .illegalInEval m => some (.illegalInEval m)
    | _ => none

def Translatable (g : graph.Graph) : admission.Violation → Prop
  | .Duplicate m => m.val < g.members.val.length
  | _ => True

def Recorded (g : graph.Graph) (v : admission.Violation) (e : admission.Error) : Prop :=
  match v with
  | .Duplicate m => ∃ p, g.members.val[m.val]? = some p ∧ e = .Duplicate p.name
  | .MissingOutput => e = .MissingOutput
  | .BranchArity k a b => e = .Arity k a b
  | .BranchOutput k a b => e = .Output k a b
  | _ => e = .Illegal v

end RustM4.Admit
