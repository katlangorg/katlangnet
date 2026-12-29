import Proofs.M4.ScanPush
import Proofs.M4.Builder

/-! A block with no rows, no clauses and only members with that same
property cannot be the enclosing clause of any discovered load.
The property includes the two namespaces of the prelude. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

inductive Rowless (g : graph.Graph) : graph.Instance → Prop where
  | make {id : graph.Instance} {a : graph.Algorithm} :
    g.bodies.val[id.val]? = some a → a.kind ≠ .Family →
    a.opens = 0#usize → a.output = 0#usize →
    (∀ (m : graph.Member) p, m ∈ a.properties.val → g.members.val[m.val]? = some p →
      Rowless g p.body) → Rowless g id

def Writable (g : graph.Graph) (site : Option modules.discover.Waiting) : Prop :=
  ∀ c, site = some c → ¬ Rowless g c.body

def WritableSites (g : graph.Graph) (xs : List modules.discover.Load) : Prop :=
  ∀ x ∈ xs, Writable g x.branch

theorem Rowless.from_names {g : graph.Graph} {n i} (path : Rowless g i) :
    Rowless {g with names := n} i := by
  induction path with
  | make read kind opens output _ ih => exact .make read kind opens output ih

namespace NoLoads

open modules.discover RustM2

def Valid (g : graph.Graph) : Task → Prop
  | .Body i c => ∀ b, c.branch = some b → Rowless g b.body → Rowless g i
  | .Row _ c | .Children _ c _ => Writable g c.branch

structure Ready (g : graph.Graph) (s : modules.discover.Scan) : Prop where
  sites : WritableSites g s.sites.val
  work : HoldsCells (Valid g) s.work

theorem Ready.add {g s p x} (ok : Ready g s) (next : Valid g x)
    (push : walk.Pending.push s.work x = .ok p) : Ready g {s with work := p} :=
  ⟨ok.sites,ok.work.push next push⟩

end NoLoads
end RustM4.SourceImage
