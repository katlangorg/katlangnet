import Proofs.M4.SourceSheetExposureBudget

/-! The bounds include visits that collection can skip for an existing
bundle and visits that read checking can skip for a known node.
A spread has one operand and the check also processes two child cursors. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

/-- Collection visits the callee of a nullary call as well. -/
def visits (x : syntax.Argument) : Nat :=
  (if x.spread then 1 else 0) + match x.expression.term with
    | .Nullary _ => 2
    | _ => 1

/-- A literal with its child cursor costs as much as a nullary call
with its callee. -/
def checks (x : syntax.Argument) : Nat := if x.spread then 5 else 2

def collecting : syntax.Worksheet → Nat
  | .Literal _ => 2
  | .Application w => 5 + (w.arguments.val.map visits).sum

def checking : syntax.Worksheet → Nat
  | .Literal _ => 3
  | .Application w => 6 + (w.arguments.val.map checks).sum

def lookups : syntax.Worksheet → Nat
  | .Literal _ => 0
  | .Application w => match w.body.term with
    | .Reference _ => 1
    | _ => 0

def Direct (a : Analysis) (n : graph.Node) : Prop :=
  ∃ x k m, graph.Graph.expr a.program n = .ok x ∧ x.term = .Read k ∧
    exposure.paths.selection a.facts a.map n = .ok (.Direct m)

mutual
/-- Expressions outside the written declaration, with their work bounds. -/
inductive Piece (a : Analysis) : graph.Node → Nat → Nat → Prop where
  | atom {n x v} : graph.Graph.expr a.program n = .ok x → Atom x.term v → Piece a n 1 2
  | call {n x f r ns d j} : graph.Graph.expr a.program n = .ok x → x.term = .Call f r →
      Direct a f → Bundle a.program r ns → Items a ns d j → Piece a n (2+d) (2+j)
  | spread {n x m s d j} : graph.Graph.expr a.program n = .ok x → x.term = .Spread m s →
      Piece a m d j → Piece a n (1+d) (3+j)

inductive Items (a : Analysis) : List graph.Node → Nat → Nat → Prop where
  | nil : Items a [] 0 0
  | cons {n ns d j b k} : Piece a n d j → Items a ns b k → Items a (n::ns) (d+b) (j+k)
end

/-- The parameter case consults the completed signature at this very
body. Its need is outside the chain starting at the parent. -/
inductive Inside (a : Analysis) (i : graph.Instance) (n : graph.Node) : Nat → Prop where
  | atom {x v} : graph.Graph.expr a.program n = .ok x → Atom x.term v → Inside a i n 0
  | localUse {x k b} : graph.Graph.expr a.program n = .ok x → x.term = .Parameter k →
      scope.Scopes.completed a.scopes a.program i k = .ok (some b) → Inside a i n 1

structure MainRow (a : Analysis) (x : graph.Algorithm) (n : graph.Node) : Prop where
  body : graph.Graph.body a.program 0#usize = .ok x
  kind : x.kind = .Inferred
  opens : Bundle a.program x.opens []
  output : Bundle a.program x.output [n]
  ingress : ∃ l, scope.Scopes.level a.scopes 0#usize = .ok l ∧ l.ingress = some .Root

structure Declaration (a : Analysis) (m : graph.Member) (i : graph.Instance) (r : Nat) : Prop where
  member : ∃ p, graph.Graph.property a.program m = .ok p ∧ p.body = i
  apart : i ≠ 0#usize
  ingress : ∃ l, scope.Scopes.level a.scopes i = .ok l ∧ l.ingress = some (.Member m)
  body : ∃ y n, graph.Graph.body a.program i = .ok y ∧ y.kind = .Written ∧ y.assignment = none ∧
    y.properties.val = [] ∧ Bundle a.program y.opens [] ∧ Bundle a.program y.output [n] ∧
    Inside a i n r
  outside : ∀ f : exposure.Flow, f.levels.links.val = Access.physical a.program a.scopes →
    ∀ k, exposure.settle.Flow.accepts f (.Outside i) ⟨k,i⟩ = .ok false

/-- Work on the actual order and property list, including the declaration. -/
inductive Board (a : Analysis) : Nat → Nat → Nat → Prop where
  | literal {x n} : MainRow a x n → x.properties.val = [] → a.scopes.order.val = [0#usize] →
      Piece a n 1 2 → Board a 2 3 0
  | application {x n m i d j r} : MainRow a x n → x.properties.val = [m] →
      a.scopes.order.val = [0#usize,i] → Piece a n (2+d) (2+j) → Declaration a m i r →
      Board a (5+d) (6+j) r

structure Ready (a : Analysis) (w : syntax.Worksheet) : Prop where
  layout : Access.Layout a.program a.scopes
  space : 4 * a.program.bodies.val.length ≤ Usize.max
  eager : a.scopes.regions.val = []
  board : Board a (collecting w) (checking w) (lookups w)

variable {a : Analysis} {n : graph.Node} {m : graph.Member} {t : Text} {g : graph.Graph}

theorem bundle {r ns} (h : Bundle g r ns) :
    ∃ xs, graph.Graph.bundle_items g r = .ok xs ∧ xs.val = ns := by
  obtain ⟨xs,get,eq⟩ := h
  exact ⟨alloc.vec.Vec.deref xs,by simp [graph.Graph.bundle_items,fetch,get],by simpa using eq⟩

theorem direct (h : Target a m n) : Direct a n := by
  obtain ⟨_,x,_,_,get,form,origin⟩ := h
  obtain ⟨src,ref,at_,selected⟩ := origin.read
  exact ⟨x,_,m,Spread.expression get,form,by simp [exposure.paths.selection,src,at_,selected]⟩

private theorem inner {e} (h : Expr t g a m true n e) :
    Piece a n (match e.term with | .Nullary _ => 2 | _ => 1) 2 := by
  obtain ⟨x,get,_,leaf⟩ := h
  generalize eq : x.term = term at leaf
  generalize e.term = expected at leaf ⊢
  cases leaf with
  | constant atom => exact .atom (Spread.expression get) (eq.symm ▸ atom)
  | nested target row => exact .call (Spread.expression get) eq (direct target) row .nil

private theorem supply {arg} (h : Supply t g a m n arg) :
    Piece a n (visits arg) (checks arg) := by
  unfold Supply at h
  split at h
  next yes =>
    obtain ⟨x,y,s,get,eq,below⟩ := h
    simp only [visits,checks,yes,↓reduceIte]
    exact .spread (Spread.expression get) eq (inner below)
  next no => simpa [visits,checks,no] using inner h

theorem arguments {ns ws} (h : List.Forall₂ (Supply t g a m) ns ws) :
    Items a ns (ws.map visits).sum (ws.map checks).sum := by
  induction h with
  | nil => exact .nil
  | cons one _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact .cons (supply one) ih

theorem inside {e p} (h : Expr t g a m false n e)
    (aligned : Ownership.Aligned a.scopes.captures)
    (prop : graph.Graph.property a.program m = .ok p) :
    Inside a p.body n (match e.term with | .Reference _ => 1 | _ => 0) := by
  obtain ⟨x,get,_,leaf⟩ := h
  generalize eq : x.term = term at leaf
  generalize e.term = expected at leaf ⊢
  cases leaf with
  | constant atom => exact .atom (Spread.expression get) (eq.symm ▸ atom)
  | read use =>
    obtain ⟨_,_,_,_,_,same,_,_,_,_,_,bound⟩ := use.completed aligned
    cases Result.ok_injective (same.symm.trans prop)
    exact .localUse (Spread.expression get) eq bound

end RustM4.Sheet.SourceSheetExposure
