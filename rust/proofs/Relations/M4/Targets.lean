import Relations.M4.Offers

/-! A provider path is a direct head followed by zero or more public
member edges. At each edge the direct namespace supplies the identity.
An unavailable namespace cannot be used as evidence of absence. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

def head (g : graph.Graph) (n : graph.Node) (term : graph.Term) (resolved : Resolution) :
    Option Open :=
  match term with
  | .Block i => some (.Provider i)
  | .Read _ => match resolved with
    | .Direct m => g.members.val[m.val]?.map fun p => .Provider p.body
    | .Pending | .Present => some .Pending
    | .Parameter _ => some (.Parameter n)
    | _ => some (.Missing n)
  | .Parameter _ => some (.Parameter n)
  | _ => some .Invalid

def surface : Namespace → Open
  | .Known id => .Provider id
  | .Pending => .Pending
  | _ => .Invalid

def unfoldOpen (f : Facts) : Open → Option Open
  | .Provider i => f.summaries.val[i.val]?.map fun a => surface a.direct
  | other => some other

def standalone : graph.Term → Bool
  | .Dot _ _ _ none _ => false
  | _ => true

inductive Path (g : graph.Graph) : graph.Node → graph.Node → List graph.Node → Prop
  | beginAt {n : graph.Node} {e} (atNode : g.nodes.val[n.val]? = some e)
      (first : standalone e.term = true) : Path g n n []
  | next {h r xs} {n : graph.Node} {e member site fall} (before : Path g r h xs)
      (atNode : g.nodes.val[n.val]? = some e) (dot : e.term = .Dot r member site none fall) :
      Path g n h (xs ++ [n])

def Segment (g : graph.Graph) (n : graph.Node) (member : graph.Name) : Prop :=
  ∃ e r site fall, g.nodes.val[n.val]? = some e ∧ e.term = .Dot r member site none fall

/-- An edge follows the declaration that its receiver shows. A name with
private declarations alone is told apart from one that nothing declares. -/
inductive Edge (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Node)
    (m : graph.Name) : Open → Open → Prop
  | carry {x} : (∀ i, x ≠ .Provider i) → Edge g s f n m x x
  | miss {i} : Exact s.properties i m none → Edge g s f n m (.Provider i) (.Missing n)
  | withheld {i k} : Shown g s f i m none → Entry s.properties i m k →
      Edge g s f n m (.Provider i) (.Private n)
  | member {i k p} : Shown g s f i m (some k) → g.members.val[k.val]? = some p →
      Edge g s f n m (.Provider i) (.Provider p.body)

structure Addressed (g : graph.Graph) (f : Facts) : Prop where
  sites : f.references.val.length = g.nodes.val.length
  block : ∀ (n : graph.Node) e i, g.nodes.val[n.val]? = some e → e.term = .Block i →
    i.val < f.summaries.val.length
  member : ∀ (m : graph.Member) p, g.members.val[m.val]? = some p →
    p.body.val < f.summaries.val.length
  direct : ∀ (n : graph.Node) r m, f.references.val[n.val]? = some r →
    r.resolution = .Direct m → m.val < g.members.val.length

structure Stamped (f : Facts) (n : graph.Node) (result : Open) (t : Facts) : Prop where
  before : ∃ r, f.references.val[n.val]? = some r ∧
    t.references.val = f.references.val.set n.val {r with «open» := result}
  frame : t = {f with references := t.references}

inductive Edges (g : graph.Graph) (s : scope.Scopes) :
    Facts → List graph.Node → Open → Open → Facts → Prop
  | stop {f x} : Edges g s f [] x x f
  | next {f t u n m x y z final ns} (atNode : Segment g n m) (step : Edge g s f n m x y)
      (observed : unfoldOpen f y = some z) (marked : Stamped f n z t)
      (rest : Edges g s t ns z final u) : Edges g s f (n::ns) x final u

def Target (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Node)
    (answer : Open) (u : Facts) : Prop :=
  ∃ h ns e r x y t, Path g n h ns ∧ g.nodes.val[h.val]? = some e ∧
    f.references.val[h.val]? = some r ∧ head g h e.term r.resolution = some x ∧
    unfoldOpen f x = some y ∧ Stamped f h y t ∧ Edges g s t ns y answer u

end RustM4.Lookup
