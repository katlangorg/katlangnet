import Relations.Encoding
import Relations.M4.Spelling

/-! The two native namespaces at acquisition. A catalogue entry fixes the
public name, order, signature and native contract. The two spellings of a
Math operation must lead to the same body, including in a shadowed scope. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel RustM2.Encoding

structure Entry where
  word : List U16
  contract : graph.Contract
  parameters : List (List U16 × graph.Mode)

def plain (spelling : String) (ps : List String) (kind : graph.Contract := .Values) : Entry :=
  ⟨units spelling,kind,ps.map fun x => (units x,.Normal)⟩

def standard : List Entry :=
  [plain "if" ["condition","whenTrue","whenFalse"],
   ⟨units "while",.Loop,[(units "step",.Meta)]⟩,
   ⟨units "repeat",.Loop,[(units "step",.Meta),(units "count",.Normal)]⟩,
   plain "atoms" ["value"],plain "range" ["start","stop"],
   plain "filter" ["collection","predicate"] .Callback,
   plain "map" ["collection","mapper"] .Callback,
   plain "order" ["collection"],plain "orderDesc" ["collection"],plain "count" ["collection"],
   plain "contains" ["collection","item"],plain "first" ["collection"],plain "last" ["collection"],
   plain "distinct" ["collection"],plain "take" ["collection","count"],plain "skip" ["collection","count"],
   plain "min" ["collection"],plain "max" ["collection"],plain "sum" ["collection"],
   plain "avg" ["collection"],plain "reduce" ["collection","reducer","initial"] .Callback,
   plain "tick" []]

def functions : List (String × String × List String) :=
  [("Pi","pi",[]),("Exp","exp",["x"]),("Abs","abs",["x"]),("Ceil","ceil",["x"]),
   ("Floor","floor",["x"]),("Round","round",["value","digits"]),("Sign","sign",["x"]),
   ("Sqrt","sqrt",["x"]),("Ln","ln",["x"]),("Lg","lg",["x"]),
   ("Sin","sin",["radians"]),("Asin","asin",["x"]),("Cos","cos",["radians"]),
   ("Acos","acos",["x"]),("Tan","tan",["radians"]),("Atan","atan",["x"]),
   ("Atan2","atan2",["y","x"]),("Pow","pow",["x","y"]),("Log","log",["value","base"]),
   ("Random","random",["start","end"]),("RandomInt","randomInt",["start","end"])]

def externalOp (op : prelude.Operation) : Entry :=
  ⟨op.name.val,.Host,op.parameters.val.map fun p => (p.val,.Normal)⟩

def Formal (g : graph.Graph) (arg : List U16 × graph.Mode) (pattern : graph.Pattern) : Prop :=
  ∃ n, Words.Spells g.names n (.text arg.1) ∧
    pattern = ⟨.Bind ⟨.New,none,n,arg.2,none,false,0#usize⟩,none,none⟩

/-- Registration gives each newly constructed binder its own physical
position. Keep the two vectors in lockstep, including empty signatures.
The list ID is the one read from the native body's parameters field. -/
inductive Positioned (id : graph.Patterns) : Nat → List graph.Pattern → List graph.Pattern → Prop where
  | empty {j} : Positioned id j [] []
  | next {i : Usize} {n : graph.Name} {mode : graph.Mode} {xs ys} :
      Positioned id (i.val + 1) xs ys →
      Positioned id i.val
        (⟨.Bind ⟨.New,none,n,mode,none,false,0#usize⟩,none,none⟩ :: xs)
        (⟨.Bind ⟨.Formal id i,none,n,mode,none,false,0#usize⟩,none,none⟩ :: ys)

def Native (g : graph.Graph) (id : graph.Instance) (kind : graph.Contract)
    (args : List (List U16 × graph.Mode)) (properties : List graph.Member) : Prop :=
  ∃ a ps, g.bodies.val[id.val]? = some a ∧ a.kind = .Native kind ∧
    a.parent = none ∧ a.module = none ∧ a.assignment = none ∧ a.pending = false ∧
    a.properties.val = properties ∧ a.opens = 0#usize ∧ a.output = 0#usize ∧ a.arms.val = [] ∧
    g.patterns.val[a.parameters.val]? = some ps ∧
    ∃ incoming, List.Forall₂ (Formal g) args incoming ∧ Positioned a.parameters 0 incoming ps.val

def Declares (g : graph.Graph) (owner : graph.Instance) (spelling : List U16)
    (m : graph.Member) (id : graph.Instance) : Prop :=
  ∃ n, Words.Spells g.names n (.text spelling) ∧
    g.members.val[m.val]? = some ⟨owner,n,none,id,true,none⟩

def Offers (g : graph.Graph) (owner : graph.Instance) (item : Entry)
    (pair : graph.Member × graph.Instance) : Prop :=
  Declares g owner item.word pair.1 pair.2 ∧ Native g pair.2 item.contract item.parameters []

def Paired (g : graph.Graph) (p : prelude.Prelude) (fn : String × String × List String)
    (ids : graph.Member × graph.Member × graph.Instance) : Prop :=
  Offers g p.math (plain fn.1 fn.2.2 .Math) (ids.1,ids.2.2) ∧
    Declares g p.owner (units fn.2.1) ids.2.1 ids.2.2

def Catalogue (g : graph.Graph) (p : prelude.Prelude) (operations : Slice prelude.Operation) : Prop :=
  Words.Spells g.names p.string (.text (units "string")) ∧
  Words.Spells g.names p.algorithm (.text (units "Algorithm")) ∧
  Words.Spells g.names p.invoke (.text (units "Invoke")) ∧
  Words.Spells g.names p.arguments (.text (units "Arguments")) ∧
  ∃ builtins directive math pairs extra,
    List.Forall₂ (Offers g p.owner) standard builtins ∧
    Offers g p.owner (plain "load" ["url"] .Load) (p.directive,directive) ∧
    Declares g p.owner (units "Math") math p.math ∧
    List.Forall₂ (Paired g p) functions pairs ∧
    List.Forall₂ (Offers g p.owner) (operations.val.map externalOp) extra ∧
    Native g p.owner .Namespace [] (builtins.map Prod.fst ++ [p.directive,math] ++
      pairs.map (·.2.1) ++ extra.map Prod.fst) ∧
    Native g p.math .Namespace [] (pairs.map Prod.fst) ∧
    ([p.owner,p.math,directive] ++ builtins.map Prod.snd ++ pairs.map (·.2.2) ++
      extra.map Prod.snd).Nodup

end RustM4.SourceImage
