import Generated.KatlangKernel

/-! A selection starts from a previously admitted program. Deferred
requests refer to the first record for the exact body. A module keeps
the load site in the document that led to it. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def site (s : modules.source.Modules) (owner : graph.Unit) : Option graph.Site :=
  if owner = 0#usize then none else
    (s.sources.val[owner.val - 1]?).bind (·.load)

def find (s : modules.source.Modules) (body : graph.Instance) (place : scope.Clause)
    (xs : List modules.source.PendingBody) : Option materialization.Request :=
  (xs.find? fun x => x.body == body).map fun x => ⟨x,place,site s x.owner⟩

def request (a : Analysis) (body : graph.Instance) : Option materialization.Request :=
  if a.deferred.admitted then
    match a.scopes.levels.val[body.val]? with
    | some l =>
      if l.serial = 0#usize then none else
        match l.ingress with
        | some (.Arm family index) => find a.modules body ⟨family,index⟩ a.modules.deferred.val
        | _ => none
    | none => none
  else none

end RustM4.Clauses
