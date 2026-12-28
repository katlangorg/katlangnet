import Relations.M4.Equations

/-! A role belongs to the immediate consumer. Only argumentless
structural edges can be bare, and only a written reference contributes
a declaration identity. The root exclusion uses the original row site. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

abbrev References := signature.roles.References
abbrev Slots := signature.roles.Slots

def bare : graph.Term → Bool
  | .Read _ | .Dot _ _ _ none _ => true
  | _ => false

def written (m : overlay.Map) (n : graph.Node) : Option graph.Node := do
  let p ← m.places.val[n.val]?
  match p.origin with
  | .Written i => some i
  | _ => none

def observation (refs : References) (n : graph.Node) : Option Reference := do
  let raw ← written refs.map n
  refs.facts.references.val[raw.val]?

def original (refs : References) (n : graph.Node) : Option scope.Occurrence := do
  let raw ← written refs.map n
  refs.scopes.sites.val[raw.val]?.join

def declared (term : graph.Term) (ref : Reference) : Option graph.Member :=
  match term with
  | .Read _ => match ref.resolution with
    | .Direct m | .Opened _ m => some m
    | _ => none
  | .Dot _ _ _ _ _ => match ref.route with
    | .Declared m => some m
    | _ => none
  | _ => none

def member (g : graph.Graph) (refs : References) (n : graph.Node) : Option graph.Member := do
  let e ← g.nodes.val[n.val]?
  let ref ← observation refs n
  declared e.term ref

def endpoint (i : graph.Instance) : Endpoint → Option graph.Instance
  | .Pending => none
  | .Refused => some i
  | .Body j | .Runtime j => some j

/-- The callable of a declaration follows its transparent endpoint. -/
def invoked (g : graph.Graph) (refs : References) (m : graph.Member) : Option graph.Instance := do
  let p ← g.members.val[m.val]?
  let info ← refs.facts.summaries.val[p.body.val]?
  endpoint p.body info.endpoint

/-- The load directive is a declaration without a callable. -/
def callee (g : graph.Graph) (refs : References) (n : graph.Node) : Option graph.Instance :=
  (member g refs n).bind fun m =>
    if m = refs.facts.prelude.directive then none else invoked g refs m

def selected : Resolution → Option graph.Member
  | .Direct m | .Opened _ m => some m
  | _ => none

/-- The callee which the structural queries read, without the recovery
of a repeated name. -/
def first (g : graph.Graph) (refs : References) (n : graph.Node) : Option graph.Instance :=
  ((observation refs n).bind fun r => selected r.resolution).bind (invoked g refs)

def contract : graph.Definition → Slots
  | .Native .Callback => .Callback
  | .Native .Loop => .Loop
  | .Native .Math | .Native .Host | .Native .Values | .Family => .Values
  | _ => .Neutral

def argumentsOf (g : graph.Graph) (id : Option graph.Instance) : Slots :=
  ((id.bind fun i => g.bodies.val[i.val]?).map fun a => contract a.kind).getD .Neutral

def argument (kind : Slots) (index : Nat) (known : Bool) (guard : Option Key) : Role :=
  let demand := guard.elim Role.Value Role.Guarded
  match kind with
  | .Values => demand
  | .Callback => if known ∧ index ≠ 1 then demand else .Callable
  | .Loop => if known ∧ index ≠ 0 then demand else .Callable
  | .Neutral => .Callable

def top (id : graph.Instance) (site : Option scope.Occurrence) : Bool :=
  site.any (fun use => use.container.val == id.val)

def row (g : graph.Graph) (refs : References) (id : graph.Instance) (l : scope.Level)
    (out : List graph.Node) (n : graph.Node) (term : graph.Term) : Role :=
  if bare term then
    match l.ingress with
    | some .Root =>
      if (callee g refs n).isSome && top id (original refs n) then .Callable else .Value
    | _ => if l.written.val.length = 1 ∧ out.length = 1 then .Callable else .Value
  else .Value

structure Present (g : graph.Graph) (refs : References) (n : graph.Node) : Prop where
  /-- Admissible syntax does not need last-duplicate recovery. -/
  uniqueNames : refs.facts.recovered.entries.val = []
  node : n.val < g.nodes.val.length
  place : n.val < refs.map.places.val.length
  raw : ∀ i, written refs.map n = some i → i.val < refs.facts.references.val.length
  property : ∀ m, member g refs n = some m → ∃ p, g.members.val[m.val]? = some p ∧
    p.body.val < refs.facts.summaries.val.length
  body : ∀ i, callee g refs n = some i → i.val < g.bodies.val.length
  choice : ∀ r m, observation refs n = some r → selected r.resolution = some m →
    ∃ p, g.members.val[m.val]? = some p ∧ p.body.val < refs.facts.summaries.val.length
  head : ∀ i, first g refs n = some i → i.val < g.bodies.val.length

end RustM4.Roles
