import Relations.M4.Initial

/-! A provider offers only a public declaration. A structural selection
can see private declarations as well. Ambiguity counts distinct providers
at one level, even when further levels would offer the same name. The
scope table keeps the first declaration of a name. Where a level repeats
the name, `offered` keeps its first public declaration, so that a private
declaration written earlier cannot hide it from an `open`. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

def Indexed (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ i n m, Entry s.properties i n m → ∃ p, g.members.val[m.val]? = some p ∧ p.name = n

inductive Shown (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance)
    (n : graph.Name) : Option graph.Member → Prop
  | absent (miss : Exact s.properties i n none) : Shown g s f i n none
  | first {m p} (hit : Entry s.properties i n m) (member : g.members.val[m.val]? = some p)
      (visible : p.public = true) : Shown g s f i n (some m)
  | later {m p out} (hit : Entry s.properties i n m) (member : g.members.val[m.val]? = some p)
      (privateAt : p.public = false) (other : Exact f.offered i n out) : Shown g s f i n out

inductive Offers (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Name) :
    List Provider → List graph.Member → Prop
  | none : Offers g s f n [] []
  | silent {v : Provider} {vs ms} (miss : Shown g s f v.key n none)
      (rest : Offers g s f n vs ms) : Offers g s f n (v :: vs) ms
  | shown {v : Provider} {vs ms m} (hit : Shown g s f v.key n (some m))
      (rest : Offers g s f n vs ms) : Offers g s f n (v :: vs) (m :: ms)

def decideAt (owner : graph.Instance) (closed : Bool) : List graph.Member → Resolution
  | [] => if closed then .Missing else .Pending
  | [m] => if closed then .Opened owner m else .Present
  | _ :: _ :: _ => .Ambiguous owner

def fallback (p : prelude.Prelude) (n : graph.Name) (miss : Miss) : Route :=
  if n = p.string then .Intrinsic miss .String
  else if n = p.invoke then .Intrinsic miss .Invoke
  else if n = p.arguments then .Intrinsic miss .Arguments
  else if n = p.algorithm then .Intrinsic miss .Algorithm
  else .Extension miss

inductive Dotted (f : Facts) (s : scope.Scopes) (n : graph.Name) : Namespace → Route → Prop
  | hold : Dotted f s n .Pending .Pending
  | stop : Dotted f s n .Failure .Failure
  | live (v) : Dotted f s n (.Runtime v) (fallback f.prelude n .May)
  | value : Dotted f s n .Value (fallback f.prelude n .Always)
  | declared {i m} : Entry s.properties i n m → Dotted f s n (.Known i) (.Declared m)
  | branch {i} : Exact s.properties i n none → Entry f.branch_names i n () →
      Dotted f s n (.Known i) (.BranchOnly i)
  | missing {i} : Exact s.properties i n none → Exact f.branch_names i n none →
      Dotted f s n (.Known i) (fallback f.prelude n .Always)

end RustM4.Lookup
