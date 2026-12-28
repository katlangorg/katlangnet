import Relations.M4.Rows
import Relations.M4.Closure
import Relations.M4.HostTree

/-! The Q-42 observation uses the same root handle, the same identified
algorithm, each output node in order, and the name table of that graph.
Stored requirements on nested members retain owner depths. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel

def permissions (rs : alloc.vec.Vec exposure.Requirement) : host.Access :=
  if rs.val.isEmpty then .Exported else
    .Captured
      (alloc.vec.Vec.from (rs.val.map (·.name)) (by simp))
      (some (alloc.vec.Vec.from (rs.val.map (fun x => (⟨x.name,some x.depth⟩ : host.Requirement)))
        (by simp)))

def reads (e : exposure.Exposure) := e.members.val.map permissions

def Decodes (e : exposure.Exposure) (g : graph.Graph) (id : graph.Instance)
    (spell : graph.Name → KatLang.Ident) (wired : KatLang.Algorithm) : Prop :=
  HostTree.View g (reads e) spell (.body id) (.body wired)

def Names (g : graph.Graph) (spell : graph.Name → KatLang.Ident)
    (r : exposure.rows.RowInputs) : Prop :=
  ∀ v ∈ r.names.val, ∀ n ∈ v.val, HostTree.Worded g spell n

/-- Slot to source-row associations use a position, even for the same
node used twice. The row port reads into this root and is filtered at
the same level. -/
def RowAt (d : Access.Network) (root : graph.Instance) (i : Nat)
    (slot : exposure.Slot) : Prop :=
  d.rows[i]? = some slot ∧ ∃ p, d.ports[slot.val]? = some p ∧ p.filter = .At root ∧
    root ∈ p.readers.val

structure RowTable (g : graph.Graph) (root : graph.Instance) (a : graph.Algorithm)
    (d : Access.Network) : Prop where
  unique : d.rows.Nodup
  assigned : ∃ v, g.rows.val[a.output.val]? = some v ∧ v.val.length = d.rows.length ∧
    ∀ i, i < v.val.length → ∃ slot, RowAt d root i slot

def Paired (g : graph.Graph) (root : graph.Instance) (a : graph.Algorithm) (d : Access.Network)
    (e : exposure.Exposure) (spell : graph.Name → KatLang.Ident) (wired : KatLang.Algorithm) :=
  ∃ v, g.rows.val[a.output.val]? = some v ∧
    v.val.length = wired.output.length ∧ v.val.length = d.rows.length ∧
    ∀ i, i < v.val.length → ∃ n slot expr, v.val[i]? = some n ∧ RowAt d root i slot ∧
      wired.output[i]? = some expr ∧ HostTree.View g (reads e) spell (.node n) (.expr expr)

end RustM4.Rows
