import Relations.M4.Guards

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

structure Inputs where
  marker : graph.Node → Option graph.Member
  gate : graph.Node → Option (Usize × Usize)
  supplied : Usize × Usize → Bool
  cost : Usize × Usize → Nat
  required : graph.Node → Bool
  guard : graph.Node → Option Key

def Inputs.missing (m : Inputs) (n : graph.Node) : Bool :=
  (m.gate n).any (fun k => !m.supplied k)

def spreads (g : graph.Graph) (refs : References) (inputs : Inputs)
    (n : graph.Node) (term : graph.Term) (slot : Role) : Bool :=
  match term with
  | .Spread _ _ => true
  | _ =>
    if (inputs.marker n).isSome then
      if bare term && (member g refs n).isSome then
        match slot with
        | .Callable => false
        | _ => !inputs.missing n && inputs.required n
      else true
    else false

def route (refs : References) (n : graph.Node) : Route :=
  ((observation refs n).map Reference.route).getD .Pending

def quiet : roles.Argument := ⟨.Neutral,none,true,0#usize⟩

def neutral (k : Option Key) : roles.Edge := ⟨.Callable,quiet,k,false⟩

/-- A marked call that is still a receiver was refused by detection, so
only a name, a path or a written spread can supply several arguments. -/
def wide (g : graph.Graph) (refs : References) (inputs : Inputs)
    (receiver : graph.Node) (term : graph.Term) (mode : Role) (unsure : Bool) : Bool :=
  match term with
  | .Spread _ _ => true
  | _ => !unsure && bare term && (member g refs receiver).isSome &&
      spreads g refs inputs receiver term mode

def extend (g : graph.Graph) (refs : References) (inputs : Inputs)
    (receiver fallback : graph.Node) (term : graph.Term) (k : Option Key) : roles.Edge :=
  let slots := argumentsOf g (callee g refs fallback)
  let mode := argument slots 0 true k
  ⟨mode,⟨slots,k,!wide g refs inputs receiver term mode k.isSome,1#usize⟩,k,true⟩

/-- A possible miss gives the receiver a role of its own only when the
callee demands a value there. A loop does so only with a written count
or state. -/
def decisive (g : graph.Graph) (refs : References) (fallback : graph.Node)
    (args : Option graph.Rows) : Bool :=
  match argumentsOf g (first g refs fallback) with
  | .Values | .Callback => true
  | .Loop => args.any fun rows => (g.rows.val[rows.val]?).any fun v => !v.val.isEmpty
  | .Neutral => false

def edge (g : graph.Graph) (refs : References) (inputs : Inputs)
    (n receiver fallback : graph.Node) (args : Option graph.Rows) (term : graph.Term) : roles.Edge :=
  match route refs n with
  | .Declared _ => ⟨.Callable,⟨argumentsOf g (callee g refs n),none,true,0#usize⟩,none,false⟩
  | .Extension .Always => extend g refs inputs receiver fallback term none
  | .Extension .May =>
    match inputs.guard receiver with
    | none => neutral none
    | some k =>
      if decisive g refs fallback args then extend g refs inputs receiver fallback term (some k)
      else neutral (some k)
  | .Intrinsic .Always _ => ⟨.Value,quiet,none,true⟩
  | .Intrinsic .May _ =>
    match inputs.guard receiver with
    | none => neutral none
    | some k => ⟨.Guarded k,quiet,some k,true⟩
  | .Failure | .Pending | .BranchOnly _ => neutral none

end RustM4.Roles
