import Proofs.M4.SourceSheetProgramsBase

/-! What an accepted worksheet leaves in the lowered graph. The facts on
nodes, rows and patterns stay true while later stages append entries.
The two algorithms are described separately because passes replace
their rows. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {t : Text} {p : Parsed} {d : raw.Document} {g h : graph.Graph}

def Reads (g : graph.Graph) (n : graph.Node) (k : graph.Name) : Prop :=
  ∃ x, g.nodes.val[n.val]? = some x ∧ x.term = .Read k

/-- A constant, or the call of the clause without arguments. -/
inductive Inner (g : graph.Graph) (k : graph.Name) (n : graph.Node) : syntax.Expression → Prop where
  | constant {x v s} : g.nodes.val[n.val]? = some x → Atom x.term v → Here x.extent s →
      Inner g k n ⟨.Literal v,s⟩
  | nested {x f r u s} : g.nodes.val[n.val]? = some x → x.term = .Call f r → Here x.extent s →
      Reads g f k → Bundle g r [] → Inner g k n ⟨.Nullary u,s⟩

/-- One written argument of the root call. -/
inductive Slot (g : graph.Graph) (k : graph.Name) (n : graph.Node) : syntax.Argument → Prop where
  | plain {e} : Inner g k n e → Slot g k n ⟨e,false⟩
  | spread {x c s e} : g.nodes.val[n.val]? = some x → x.term = .Spread c (some s) →
      Inner g k c e → Slot g k n ⟨e,true⟩

/-- The single row of the clause. -/
inductive Item (t : Text) (g : graph.Graph) (ps : List graph.Pattern) (n : graph.Node) :
    syntax.Expression → Prop where
  | constant {x v s} : g.nodes.val[n.val]? = some x → Atom x.term v → Here x.extent s →
      Item t g ps n ⟨.Literal v,s⟩
  | read {x k u s q b} : g.nodes.val[n.val]? = some x → x.term = .Read k → Here x.extent s →
      Word t g k u → q ∈ ps → q.kind = .Bind b → b.name = k → Item t g ps n ⟨.Reference u,s⟩

/-- A binder as the lowering stored it. -/
def Plain (i : graph.Patterns) (n : Nat) (q : graph.Pattern) : Prop :=
  ∃ (w : graph.Name) (m : graph.Mode) (k : Option graph.Site) (j : Usize), j.val = n ∧
    q.kind = .Bind (Heads.capture w m k false (.Formal i j)) ∧
    q.written = q.origin ∧ m ≠ .Meta

structure Call (g : graph.Graph) (k : graph.Name) (row callee : graph.Node) (args : graph.Rows)
    (slots : List graph.Node) (w : syntax.Application) : Prop where
  row : ∃ x, g.nodes.val[row.val]? = some x ∧ x.term = .Call callee args ∧ Here x.site w.site
  callee : Reads g callee k
  args : Bundle g args slots
  each : List.Forall₂ (Slot g k) slots w.arguments.val

/-- Parts of an algorithm that stay as the lowering wrote them. -/
structure Shell (g : graph.Graph) (x : graph.Algorithm) : Prop where
  pending : x.pending = false
  block : x.block = false
  module : x.module = none
  opens : Bundle g x.opens []
  whole : x.assignment = none

/-- The root algorithm with its members and its one row. -/
structure Main (g : graph.Graph) (x : graph.Algorithm) (ms : List graph.Member)
    (row : graph.Node) : Prop extends Shell g x where
  kind : x.kind = .Inferred
  head : x.parameters = 0#usize
  arms : x.arms.val = []
  members : x.properties.val = ms
  output : Bundle g x.output [row]

/-- The body of the clause. Its one arm names the body itself. -/
structure Proc (g : graph.Graph) (i : graph.Instance) (x : graph.Algorithm)
    (item : graph.Node) : Prop extends Shell g x where
  kind : x.kind = .Written
  arm : ∃ y, x.arms.val = [y] ∧ y.body = i ∧ y.patterns = x.parameters
  members : x.properties.val = []
  output : Bundle g x.output [item]

structure Head (t : Text) (g : graph.Graph) (i : graph.Patterns) (ps : List graph.Pattern)
    (ws : List syntax.Parameter) : Prop where
  read : ∃ v, g.patterns.val[i.val]? = some v ∧ v.val = ps
  binders : List.Forall₂ (Binder t g) ps ws
  plain : ∀ n q, ps[n]? = some q → Plain i n q

/-- The addresses of the clause and of the root call. -/
structure Cast where
  member : graph.Member
  prop : graph.Property
  proc : graph.Algorithm
  params : List graph.Pattern
  item : graph.Node
  callee : graph.Node
  args : graph.Rows
  slots : List graph.Node

structure Clause (t : Text) (g : graph.Graph) (i : graph.Instance) (row : graph.Node) (c : Cast)
    (w : syntax.Application) : Prop where
  member : g.members.val[c.member.val]? = some c.prop
  owner : c.prop.owner = i
  site : Here c.prop.site w.name
  hidden : c.prop.public = false
  mark : c.prop.marker = none
  word : Word t g c.prop.name w.name
  body : g.bodies.val[c.prop.body.val]? = some c.proc
  proc : Proc g c.prop.body c.proc c.item
  head : Head t g c.proc.parameters c.params w.parameters.val
  item : Item t g c.params c.item w.body
  call : Call g c.prop.name row c.callee c.args c.slots w
  apart : c.prop.body ≠ i

/-- The whole worksheet at the root `i`. -/
inductive Scene (t : Text) (g : graph.Graph) (i : graph.Instance) (x : graph.Algorithm)
    (row : graph.Node) : Option Cast → syntax.Worksheet → Prop where
  | literal {v y} : g.bodies.val[i.val]? = some x → Main g x [] row →
      g.nodes.val[row.val]? = some y → Atom y.term v → Scene t g i x row none (.Literal v)
  | call {c w} : g.bodies.val[i.val]? = some x → Main g x [c.member] row →
      Clause t g i row c w → Scene t g i x row (some c) (.Application w)

/-- Everything a scene reads survives when entries are appended. -/
theorem Inner.keep {k n w} (keep : SourceImage.Preserved g h) (x : Inner g k n w) : Inner h k n w := by
  obtain ⟨nodes,_,_,_,rows,_⟩ := keep
  cases x with
  | constant get a s => exact .constant (nodes _ _ get) a s
  | nested get form s f r =>
    obtain ⟨y,at_,eq⟩ := f
    obtain ⟨v,row,eqs⟩ := r
    exact .nested (nodes _ _ get) form s ⟨y,nodes _ _ at_,eq⟩ ⟨v,rows _ _ row,eqs⟩

theorem Slot.keep {k n w} (keep : SourceImage.Preserved g h) (x : Slot g k n w) : Slot h k n w := by
  cases x with
  | plain e => exact .plain (e.keep keep)
  | spread get form e => exact .spread (keep.1 _ _ get) form (e.keep keep)

private theorem bundle_keep {i ns} (keep : SourceImage.Preserved g h) (x : Bundle g i ns) :
    Bundle h i ns := by
  obtain ⟨v,row,eq⟩ := x
  exact ⟨v,keep.2.2.2.2.1 _ _ row,eq⟩

theorem Call.keep {k row f args ns w} (keep : SourceImage.Preserved g h)
    (x : Call g k row f args ns w) : Call h k row f args ns w := by
  obtain ⟨⟨y,at_,form⟩,⟨z,read,term⟩,bundle,each⟩ := x
  exact ⟨⟨y,keep.1 _ _ at_,form⟩,⟨z,keep.1 _ _ read,term⟩,bundle_keep keep bundle,
    each.imp fun _ _ => Slot.keep keep⟩

private theorem word_keep {n s} (keep : SourceImage.Preserved g h) (x : Word t g n s) : Word t h n s :=
  keep.2.2.2.2.2.2.1 _ _ x

private theorem binders_keep {ps ws} (keep : SourceImage.Preserved g h)
    (x : List.Forall₂ (Binder t g) ps ws) : List.Forall₂ (Binder t h) ps ws :=
  x.imp fun _ _ ⟨b,kind,here,word,mode⟩ => ⟨b,kind,here,word_keep keep word,mode⟩

theorem Item.keep {ps n w} (keep : SourceImage.Preserved g h) (x : Item t g ps n w) :
    Item t h ps n w := by
  cases x with
  | constant get a s => exact .constant (keep.1 _ _ get) a s
  | read get form s word mem bind same =>
    exact .read (keep.1 _ _ get) form s (word_keep keep word) mem bind same

theorem Shell.keep {x} (keep : SourceImage.Preserved g h) (y : Shell g x) : Shell h x :=
  ⟨y.pending,y.block,y.module,bundle_keep keep y.opens,y.whole⟩

theorem Main.keep {x ms row} (keep : SourceImage.Preserved g h) (y : Main g x ms row) :
    Main h x ms row :=
  ⟨y.toShell.keep keep,y.kind,y.head,y.arms,y.members,bundle_keep keep y.output⟩

theorem Proc.keep {i x n} (keep : SourceImage.Preserved g h) (y : Proc g i x n) : Proc h i x n :=
  ⟨y.toShell.keep keep,y.kind,y.arm,y.members,bundle_keep keep y.output⟩

theorem Clause.keep {i row c w} (keep : SourceImage.Preserved g h) (y : Clause t g i row c w) :
    Clause t h i row c w where
  member := keep.2.1 _ _ y.member
  owner := y.owner
  site := y.site
  hidden := y.hidden
  mark := y.mark
  word := word_keep keep y.word
  body := keep.2.2.1 _ _ y.body
  proc := y.proc.keep keep
  head := ⟨by obtain ⟨v,get,eq⟩ := y.head.read; exact ⟨v,keep.2.2.2.2.2.1 _ _ get,eq⟩,
    binders_keep keep y.head.binders,y.head.plain⟩
  item := y.item.keep keep
  call := y.call.keep keep
  apart := y.apart

theorem Scene.keep {i x row c w} (keep : SourceImage.Preserved g h) (y : Scene t g i x row c w) :
    Scene t h i x row c w := by
  cases y with
  | literal at_ main node atom => exact .literal (keep.2.2.1 _ _ at_) (main.keep keep) (keep.1 _ _ node) atom
  | call at_ main clause => exact .call (keep.2.2.1 _ _ at_) (main.keep keep) (clause.keep keep)

end RustM4.Sheet.SourceSheetPrograms
