import Relations.M4.Spelling
import Relations.M4.Written

/-! Raw pattern positions have a physical location and an origin. Only
a real collecting marker has a star location. Binding holes have their
own names, no source location and no meaning as a core clause head. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel Words

def At (r : lower.Region) (s : Option source.Span) : Option graph.Site :=
  s.map (fun x => ⟨r.unit,x⟩)

def Present (r : lower.Region) (t : Slice U16) (d : raw.Document) : raw.Pattern → Prop
  | .Bind b => Within t b.name
  | .Text s _ => Within t s
  | .Number id _ _ => ∃ a, d.numbers.val[id.val]? = some a ∧
      Representable a.coefficient.val a.quantum.val
  | .List p _ | .Sequence p _ => r.patterns.val + p.val ≤ Usize.max
  | .Boolean .. | .Hole .. => True

def attributes (r : lower.Region) : raw.Binder → graph.Mode × Option graph.Site
  | .Fixed => (.Normal,none)
  | .Collect s => (.Collecting,some ⟨r.unit,s⟩)
  | .Meta => (.Meta,none)

def located (k : graph.PatternKind) (s : Option graph.Site) : graph.Pattern := ⟨k,s,s⟩

def capture (n : graph.Name) (mode : graph.Mode) (mark : Option graph.Site)
    (hole : Bool) (slot : graph.Record) : graph.Capture :=
  { «name» := n, mode, marker := mark, record := slot, original := none, hole, entry := 0#usize }

def Corresponds (r : lower.Region) (t : Slice U16) (d : raw.Document)
    (words : graph.Names) (slot : graph.Record) (p : raw.Pattern) (q : graph.Pattern) : Prop :=
  match p with
  | .Bind b =>
    let attr := attributes r b.binder
    ∃ n, Spells words n (SourceWord t b.name) ∧
      q = located (.Bind (capture n attr.1 attr.2 false slot)) (At r (some b.name))
  | .Hole n =>
    ∃ name₁, Spells words name₁ (.synthetic r.unit n false) ∧
      q = located (.Bind (capture name₁ .Normal none true slot)) none
  | .Number i neg s =>
    ∃ m n, d.numbers.val[i.val]? = some m ∧
      Representable m.coefficient.val m.quantum.val ∧ FiniteRecord neg m.coefficient.val m.quantum.val n ∧
      q = located (.Number n) (At r (some s))
  | .Text u s =>
    ∃ n, Spells words n (SourceWord t u) ∧ q = located (.Text n) (At r (some s))
  | .Boolean b s => q = located (.Boolean b) (At r (some s))
  | .Sequence id s =>
    ∃ j, j.val = r.patterns.val + id.val ∧ q = located (.Sequence j) (At r s)
  | .List id s =>
    ∃ j, j.val = r.patterns.val + id.val ∧ q = located (.List j) (At r s)

/-- Every top-level binder, including repeated occurrences, gets a record
of its position in its own list. Nested lists keep independent addresses. -/
inductive Placed (r : lower.Region) (t : Slice U16) (d : raw.Document)
    (words : graph.Names) (id : graph.Patterns) :
    Nat → List raw.Pattern → List graph.Pattern → Prop where
  | nil {pos} : Placed r t d words id pos [] []
  | cons {pos ps qs p q} {i : Usize} :
    i.val = pos → Corresponds r t d words (.Formal id i) p q →
    Placed r t d words id (pos+1) ps qs →
    Placed r t d words id pos (p::ps) (q::qs)

def Installed (r : lower.Region) (t : Slice U16) (d : raw.Document) (g : graph.Graph) : Prop :=
  ∀ (i : Nat) ps, d.tree.patterns.val[i]? = some ps →
    ∃ (id : graph.Patterns), ∃ qs, id.val = r.patterns.val + i ∧
      g.patterns.val[id.val]? = some qs ∧ Placed r t d g.names id 0 ps.val qs.val

end RustM4.Heads
