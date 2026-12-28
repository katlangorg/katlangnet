import Relations.M4.Votes
import Relations.M4.Demand

/-! Enter the G6 reference kernel with the occurrences in written order.
Identity distinguishes callees having identical eventual signatures.
An unconditional read subsumes all later occurrences of that identity.
Two guarded reads subsume one another only with the same guard. -/

namespace RustM4.Equations

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Read := signature.Read
abbrev Trigger := graph.Instance × Option signature.Key
abbrev Decode := graph.Patterns → Patterns

def request (decl : List signature.Signature) (uses : List signature.Use) (n : graph.Node) :
    Option Read := do
  let u ← uses[n.val]?
  let id ← u.callee
  let some (.Known target) := decl[id.val]? | none
  match u.role with
  | .Callable => none
  | .Value => some ⟨n,id,target,none⟩
  | .Guarded k => some ⟨n,id,target,some k⟩

def Keyed (s : signature.System) (n : graph.Node) : Prop :=
  ∃ u, s.uses.val[n.val]? = some u ∧
    (∀ i, u.callee = some i → i.val < s.signatures.val.length) ∧
    ∀ k, u.role = .Guarded k → k.val < Usize.max

def enter (seen : List Trigger) (r : Option Read) : List Read :=
  match r with
  | none => []
  | some x => if (x.identity,none) ∈ seen ∨ (x.identity,x.guard) ∈ seen then [] else [x]

def tag (r : Read) : Trigger := (r.identity,r.guard)

def assemble (decl : List signature.Signature) (uses : List signature.Use) :
    List graph.Node → List Trigger → List Read
  | [],_ => []
  | n::ns,seen =>
    let batch := enter seen (request decl uses n)
    batch ++ assemble decl uses ns (batch.map tag ++ seen)

def decodeRead (decode : Decode) (r : Read) : Reference :=
  ⟨match r.target with
   | .Equation k => .member k.val
   | .External p => .external (decode p),
   r.identity.val,r.guard.map (·.val)⟩

def equation (decode : Decode) (forwardable : List KatLang.Ident)
    (e : signature.Equation) : Equation :=
  ⟨decode e.own,forwardable,e.reads.val.map (decodeRead decode),e.link⟩

def project (s : signature.System) (decode : Decode) (forwardable : graph.Instance → List KatLang.Ident) :
    System :=
  System.ofList (s.equations.val.map fun e => equation decode (forwardable e.owner) e)

def bounded (size : Nat) (r : Read) : Prop :=
  (∀ k, r.target = .Equation k → k.val < size) ∧
    (∀ k, r.guard = some k → k.val < size)

def safe (s : signature.System) : Prop :=
  ∀ e ∈ s.equations.val, ∀ r ∈ e.reads.val, bounded s.equations.val.length r

end RustM4.Equations
