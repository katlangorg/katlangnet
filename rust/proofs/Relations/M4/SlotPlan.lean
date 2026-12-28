import Relations.M4.Closure
import Relations.M4.Physical

/-! Initial lexical and structural summaries are distinct, even if a
receiver points back to its own declaration. Slot addresses are relative
to the whole arena. They do not depend on the visitation order. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

abbrev Places := exposure.Places

def Clean (p : Port) := p.needs.val = [] ∧ p.readers.val = []

def FirstSlots (ps : List Port) (base count : Nat) :=
  ps.length = count ∧ ∀ k, k < count →
    ∃ i : graph.Instance, ∃ p, i.val = base + k ∧ ps[k]? = some p ∧
      p.filter = .Outside i ∧ Clean p

def OtherSlots (ps : List Port) (ws : List Places) (base first count : Nat) :=
  ps.length = count * 3 ∧ ws.length = count ∧ ∀ k, k < count →
    ∃ i : graph.Instance, ∃ w c x o, i.val = base + k ∧ ws[k]? = some w ∧
      w.consult.val = first + k*3 ∧ w.crossed.val = first + k*3 + 1 ∧
      w.opened.val = first + k*3 + 2 ∧
      ps[k*3]? = some c ∧ ps[k*3+1]? = some x ∧ ps[k*3+2]? = some o ∧
      c.filter = .At i ∧ x.filter = .At i ∧ o.filter = .Trail ∧ Clean c ∧ Clean x ∧ Clean o

def Planned (n : Nat) (f : Flow) : Prop :=
  ∃ ps qs, f.sets.val = ps ++ qs ∧ FirstSlots ps 0 n ∧ OtherSlots qs f.places.val 0 n n

end RustM4.Access
