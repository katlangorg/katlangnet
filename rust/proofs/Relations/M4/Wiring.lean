import Relations.M4.Differences

/-! A host scope token is the natural number in the level slot. Reads
of openings and properties need not be injective: neither contributes
to declaring-scope identity. Parameter names are decoded consistently
at each handle. A finite path must follow the actual parent links. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel

inductive Wired (g : graph.Graph) (params : graph.Patterns → List KatLang.Ident) :
    Option graph.Parent → Option KatLang.ScopeCtx → Prop where
  | none : Wired g params none none
  | level {i : graph.Parent} {l : graph.HostLevel} {a : graph.Algorithm}
      {token : Usize} {parent opens declarations} :
    g.levels.val[i.val]? = some l → l.token = some token →
    g.bodies.val[l.view.val]? = some a → Wired g params a.parent parent →
    Wired g params (some i) (some (.mk parent (params a.parameters) opens declarations
      [] [] none (some (.host token.val))))

def native : graph.Definition → Usize
  | .Native _ => 1#usize
  | _ => 0#usize

def wire : Option graph.Parent → List Usize
  | none => [0#usize]
  | some p => [1#usize,p]

def blockCode (a : graph.Algorithm) : List Usize :=
  native a.kind :: a.identity :: wire a.parent

def NodeNumber (g : graph.Graph) (i : graph.Node) (x : graph.Number) : Prop :=
  ∃ e, g.nodes.val[i.val]? = some e ∧ e.term = .Number x

def NestedBlock (g : graph.Graph) (i : graph.Node) (a : graph.Algorithm) : Prop :=
  ∃ e id, g.nodes.val[i.val]? = some e ∧ e.term = .Block id ∧
    g.bodies.val[id.val]? = some a

def SameKey (l r : catalog.Key) : Prop :=
  l.symbols.val = r.symbols.val ∧ l.coefficients.val = r.coefficients.val

end RustM4.Written
