import Relations.M4.StaticAccess

/-! Relate the rule's parallel rounds to the dependency graph.
The interfaces are the real member declarations. All other slots
(consultations, trails, shared bundles and root rows) propagate within
one round. Only the member interfaces can carry facts between rounds. -/

namespace RustM4.Access.Judgment

open Aeneas.Std katlang_kernel KatLang KatLang.NavigationSourceDomain

abbrev Facts := Slot → Need → Prop

structure Interface where
  id : Slot
  declaring : graph.Instance
  path : List String

structure Model where
  network : Network
  publicSlots : List Interface
  binders : List Need
  spell : Spell

def exposed (m : Model) (i : Slot) := ∃ x ∈ m.publicSlots, x.id = i

def cites (m : Model) (x : Interface) (n : Need) (row : MemberExposure) : Prop :=
  row.path = x.path ∧ ∃ k, distance n.owner (m.network.paths x.declaring) = some k ∧
    (m.spell n.name, some k) ∈ row.owners.getD []

/-- Pair the postorder occurrences before comparing metadata. A display
path can occur in multiple anonymous siblings or clause bodies. -/
def reported (m : Model) (tree : Expr) (i : Slot) (n : Need) : Prop :=
  ∃ pair ∈ m.publicSlots.zipIdx, pair.1.id = i ∧
    ∃ row, (memberExposures tree)[pair.2]? = some row ∧ cites m pair.1 n row

def Metadata (m : Model) (x : Interface) (row : MemberExposure) : Prop :=
  row.path = x.path ∧
    match row.owners with
    | none => row.exposure = .exported
    | some os => os ≠ [] ∧ os.Nodup ∧
      row.exposure = .localCapturedAncestorParams (normalizeIdents (os.map Prod.fst)) ∧
      ∀ o ∈ os, ∃ n ∈ m.binders, ∃ k, o = (m.spell n.name, some k) ∧
        distance n.owner (m.network.paths x.declaring) = some k

structure Aligned (m : Model) (tree : Expr) : Prop where
  unique : (m.publicSlots.map Interface.id).Nodup
  each : List.Forall₂ (Metadata m) m.publicSlots (memberExposures tree)

inductive Charge (m : Model) (prior : Facts) : Slot → Need → Prop where
  | start {i n} : Holds m.network.ports i n → Charge m prior i n
  | read {i j n} : prior i n → Reads m.network i j → Permitted m.network j n →
      Charge m prior j n
  | via {i j n} : Charge m prior i n → ¬exposed m i → Reads m.network i j →
      Permitted m.network j n → Charge m prior j n

def advanceRound (m : Model) (prior : Facts) (i : Slot) (n : Need) :=
  exposed m i ∧ Charge m prior i n

def Included (a b : Facts) : Prop := ∀ i n, a i n → b i n

def Justified (m : Model) (a : Facts) := Included a (Reaches m.network)

def Faithful (m : Model) (e : Expr) :=
  Aligned m e ∧ ∀ i n, reported m e i n ↔ exposed m i ∧ Reaches m.network i n

def installed (ctx : NSD.Reader) (e : Expr) := mapExpr deriveRule ctx e

/-- A local simulation obligation for one parallel round. It is
quantified over all admissible annotations, including those strictly
below the least fixed point. The conclusion does not assume convergence
or the result of the work queue. -/
structure Local (m : Model) (ctx : NSD.Reader) (shape : Expr → Prop) : Prop where
  layout : ∀ e, shape e → Aligned m e
  complete : ∀ e, shape e → (installed ctx e).2 = true
  preserve : ∀ e, shape e → shape (installed ctx e).1
  reads : ∀ e, shape e → ∀ i n, reported m (installed ctx e).1 i n ↔
    advanceRound m (reported m e) i n
  canonical : ∀ e, shape e →
    Included (reported m (installed ctx e).1) (reported m e) →
      (memberExposures (installed ctx e).1 == memberExposures e) = true
  closure : ∀ e, shape e →
    (memberExposures (installed ctx e).1 == memberExposures e) = true →
      chkExpr (.exposure ruleMode) ctx e = true
  extensional : ∀ e, shape e →
    (memberExposures (installed ctx e).1 == memberExposures e) = true →
      Included (reported m (installed ctx e).1) (reported m e)

structure Basis (m : Model) (ctx : NSD.Reader) (shape : Expr → Prop) (erased : Expr) : Prop
    extends Local m ctx shape where
  unwired : unwiredExpr erased = true
  start : shape erased
  empty : ∀ i n, ¬reported m erased i n
  members : m.publicSlots.length ≤ (sizeExpr erased).1
  names : m.binders.length ≤ (sizeExpr erased).2 + (ctx.map fun level => level.params.length).sum + 1
  seeds : ∀ i n, Holds m.network.ports i n → n ∈ m.binders

end RustM4.Access.Judgment
