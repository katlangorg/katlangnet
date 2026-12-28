import Relations.M4.Enrollment

/-! Scope traversal. A path records one owner per body instance and one
lexical site per expression instance. The memory bounds and validity of
addresses are required only on prefixes starting at the submitted root. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

abbrev Jobs := List scope.Task

def hasParent (s : scope.Scopes) (i : graph.Instance) : Prop :=
  ∃ l, s.levels.val[i.val]? = some l ∧ l.ingress ≠ none

inductive Permitted (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (ts : Jobs) :
    scope.Task → Prop
  | shared {e : scope.Entry} {l} (seen : s.levels.val[e.body.val]? = some l) (taken : l.ingress ≠ none) :
      Permitted g p s ts (.Enter e)
  | openLevel {e a l outer} (slot : Fresh g s e a l outer ts)
      (placed : hasParent s (lexical p e a)) : Permitted g p s ts (.Enter e)
  | present {n : graph.Node} {old} (r) (seen : s.sites.val[n.val]? = some (some old)) :
      Permitted g p s ts (.Visit n r)
  | occurrence {n : graph.Node} {e l} {r : scope.Occurrence} {next} (read : g.nodes.val[n.val]? = some e)
      (openSite : s.sites.val[n.val]? = some none) (here : s.levels.val[r.owner.val]? = some l)
      (bound : continues g p n r e.term = some next) (room : ts.length < Usize.max)
      (space : l.occurrences.val.length < Usize.max) : Permitted g p s ts (.Visit n r)
  | childrenAt {n : graph.Node} {e} {xs : List Address} (r) (i : Usize) (read : g.nodes.val[n.val]? = some e)
      (order : children g e.term = some xs) (space : xs.length ≤ Usize.max)
      (room : ts.length + 2 ≤ Usize.max) : Permitted g p s ts (.Children n r i)

structure Attached (s : scope.Scopes) (n : graph.Node) (r : scope.Occurrence)
    (l : scope.Level) (t : scope.Scopes) : Prop where
  levels : ∃ v : alloc.vec.Vec graph.Node, v.val = l.occurrences.val ++ [n] ∧
    t.levels.val = s.levels.val.set r.owner.val {l with occurrences := v}
  sites : t.sites.val = s.sites.val.set n.val (some r)
  order : t.order = s.order
  regions : t.regions = s.regions
  properties : t.properties = s.properties
  binders : t.captures = s.captures
  index : t.indexed = s.indexed
  promoted : t.inferred = s.inferred
  unused : t.unused = s.unused

inductive Event (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (ts : Jobs) :
    scope.Task → scope.Scopes → Jobs → Prop
  | shared {e : scope.Entry} {l} (seen : s.levels.val[e.body.val]? = some l) (taken : l.ingress ≠ none) :
      Event g p s ts (.Enter e) s ts
  | openLevel {e a l outer t jobs} (slot : Fresh g s e a l outer ts)
      (placed : hasParent s (lexical p e a)) (registered : Enrolled g p s e a l outer t jobs) :
      Event g p s ts (.Enter e) t (jobs ++ ts)
  | present {n : graph.Node} {old} (r) (seen : s.sites.val[n.val]? = some (some old)) :
      Event g p s ts (.Visit n r) s ts
  | occurrence {n : graph.Node} {e l} {r : scope.Occurrence} {t next} (read : g.nodes.val[n.val]? = some e)
      (openSite : s.sites.val[n.val]? = some none) (here : s.levels.val[r.owner.val]? = some l)
      (bound : continues g p n r e.term = some next) (record : Attached s n r l t) :
      Event g p s ts (.Visit n r) t (next :: ts)
  | last {n : graph.Node} {e} {xs : List Address} (r) (i : Usize) (read : g.nodes.val[n.val]? = some e)
      (order : children g e.term = some xs) (done : xs[i.val]? = none) :
      Event g p s ts (.Children n r i) s ts
  | child {n : graph.Node} {e xs x pos} (r : scope.Occurrence) (i j : Usize)
      (read : g.nodes.val[n.val]? = some e) (order : children g e.term = some xs)
      (index : xs[i.val]? = some (address (x,pos))) (advance : j.val = i.val + 1) :
      Event g p s ts (.Children n r i) s
        (.Visit x {r with parent := some n, position := pos} :: .Children n r j :: ts)

inductive Prefix (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (xs : Jobs) :
    scope.Scopes → Jobs → Prop
  | refl : Prefix g p s xs s xs
  | next {t u x ts us} (earlier : Prefix g p s xs t (x :: ts)) (event : Event g p t ts x u us) :
      Prefix g p s xs u us

def Bounded (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (xs : Jobs) : Prop :=
  ∀ t x ts, Prefix g p s xs t (x :: ts) → Permitted g p t ts x

end RustM4.Ownership
