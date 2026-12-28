import Relations.M4.HeadStorage

/-! Address translation has five independent bases. A translated edge
is a natural-number sum, never an equality modulo the pointer width.
A shared edge therefore stays shared. Both the identifier location and
its containing expression's extent belong to the same source unit. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel Words

def Edge (base fromId target : Usize) : Prop := target.val = base.val + fromId.val
def Room (base id : Usize) : Prop := base.val + id.val ≤ Usize.max

def Optional (base : Usize) : Option raw.Bundle → Option graph.Rows → Prop
  | none,none => True
  | some i,some j => Edge base i j
  | _,_ => False

def Fits (r : lower.Region) (t : Slice U16) (d : raw.Document) : raw.Form → Prop
  | .Number id => ∃ a, d.numbers.val[id.val]? = some a ∧
      Representable a.coefficient.val a.quantum.val
  | .Text s _ | .Resolve s => Within t s
  | .Boolean .. | .Empty | .Load | .Placeholder => True
  | .Grace n _ | .Spread n _ | .Unary _ n => Room r.nodes n
  | .Block i => Room r.bodies i
  | .List i | .Capture i => Room r.bundles i
  | .Select n i | .Call n i => Room r.nodes n ∧ Room r.bundles i
  | .Dot a s args b =>
    Room r.nodes a ∧ Within t s ∧ Room r.nodes b ∧ ∀ i, args = some i → Room r.bundles i
  | .Binary _ a b => Room r.nodes a ∧ Room r.nodes b
  | .Comparison n c => Room r.nodes n ∧ Room r.chains c

inductive Image (r : lower.Region) (t : Slice U16) (d : raw.Document) (names : graph.Names) :
    raw.Form → graph.Term → Prop where
  | number {i : lexer.NumberId} {m n} : d.numbers.val[i.val]? = some m →
    Representable m.coefficient.val m.quantum.val → FiniteRecord false m.coefficient.val m.quantum.val n →
    Image r t d names (.Number i) (.Number n)
  | string {s id b} : Spells names id (SourceWord t s) →
    Image r t d names (.Text s b) (.Text id b)
  | boolean {b} : Image r t d names (.Boolean b) (.Boolean b)
  | empty : Image r t d names .Empty .Empty
  | resolve {s id} : Spells names id (SourceWord t s) →
    Image r t d names (.Resolve s) (.Read id)
  | load {id} : Spells names id (.text [108#u16,111#u16,97#u16,100#u16]) →
    Image r t d names .Load (.Read id)
  | placeholder : Image r t d names .Placeholder .Hole
  | grace {n j} {g : raw.Grace} : Edge r.nodes n j →
    Image r t d names (.Grace n g) (.Grace j g.prefix g.suffix)
  | block {a b} : Edge r.bodies a b → Image r t d names (.Block a) (.Block b)
  | capture {a b} : Edge r.bundles a b → Image r t d names (.Capture a) (.Capture b)
  | list {a b} : Edge r.bundles a b → Image r t d names (.List a) (.List b)
  | call {a b f ps} : Edge r.nodes a f → Edge r.bundles b ps →
    Image r t d names (.Call a b) (.Call f ps)
  | dot {a s args b x n ys z} : Edge r.nodes a x → Spells names n (SourceWord t s) →
    Optional r.bundles args ys → Edge r.nodes b z →
    Image r t d names (.Dot a s args b) (.Dot x n (some ⟨r.unit,s⟩) ys z)
  | project {a b x ys} : Edge r.nodes a x → Edge r.bundles b ys →
    Image r t d names (.Select a b) (.Select x ys)
  | spread {n j s} : Edge r.nodes n j →
    Image r t d names (.Spread n s) (.Spread j (some ⟨r.unit,s⟩))
  | unary {a b op} : Edge r.nodes a b → Image r t d names (.Unary op a) (.Unary op b)
  | binary {a b op x y} : Edge r.nodes a x → Edge r.nodes b y →
    Image r t d names (.Binary op a b) (.Binary op x y)
  | chain {a b x y} : Edge r.nodes a x → Edge r.chains b y →
    Image r t d names (.Comparison a b) (.Comparison x y)

def Node (r : lower.Region) (t : Slice U16) (d : raw.Document) (names : graph.Names)
    (a : raw.Expr) (b : graph.Expression) : Prop :=
  Image r t d names a.form b.term ∧
    b.site = Heads.At r a.span ∧ b.extent = Heads.At r a.written

def Link (r : lower.Region) (a : raw.Link) (b : graph.Link) : Prop :=
  a.operator = b.op ∧ Edge r.nodes a.operand b.operand

/-- Each address in the old interval names the corresponding value in
the new interval. Earlier documents can occupy a nonempty prefix. -/
def Section {α β : Type} (base : Usize) (source : List α) (target : List β)
    (repr : α → β → Prop) : Prop :=
  ∀ (i : Nat) x, source[i]? = some x → ∃ y, target[base.val+i]? = some y ∧ repr x y

structure Rebased (r : lower.Region) (t : Slice U16) (d : raw.Document) (g : graph.Graph) : Prop where
  nodes : Section r.nodes d.tree.nodes.val g.nodes.val (Node r t d g.names)
  rows : Section r.bundles d.tree.bundles.val g.rows.val
    (fun xs ys => List.Forall₂ (Edge r.nodes) xs.val ys.val)
  links : Section r.chains d.tree.links.val g.links.val
    (fun xs ys => List.Forall₂ (Link r) xs.val ys.val)
  heads : Heads.Installed r t d g

end RustM4.Lowering
