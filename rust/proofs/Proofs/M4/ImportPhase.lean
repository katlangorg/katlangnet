import Proofs.M4.ImportReceived
import Proofs.M4.ImportOrigin
import Proofs.M4.ImportDeep
import Proofs.M4.ImportScheduled
import Proofs.M4.ImportRooted

/-! Outcomes of accepting a source response. At a size refusal the
request is already logged but there is no new source. A syntax or
height refusal preserves the new unrooted unit. Only the last case
starts a child. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

abbrev Text := RustM2.Vec U16
abbrev Sites := RustM2.Vec modules.discover.Load

structure Saved (l : Loader) (g : graph.Graph) (r : Request) (room : Room) (text : Text)
    (s : modules.source.Source) (v : Sources) : Prop where
  length : text.val.length ≤ 2097152
  paid : l.state.aggregate.val + text.val.length ≤ l.limits.aggregate.val
  origin : Loader.origin l g r = .ok s.site
  parsed : parser.parse (alloc.vec.Vec.deref text) l.capacity room.profile = .ok s.tree
  entry : s = received r text s.tree s.site
  table : v.val = l.state.sources.val ++ [s]

def Reported (r : Request) (n out : reports.Reports) (why : modules.source.Issue) :=
  reports.Reports.record n .Loading r.site (.Loading why) .Error = .ok out

inductive Reply (l : Loader) (g : graph.Graph) (n : reports.Reports) (r : Request) (room : Room)
    (text : Text) (units : List graph.Unit) (todo : List Step) :
    Loader → graph.Graph → reports.Reports → List graph.Unit → List Step → Prop where
  | length {out} : text.val.length > 2097152 →
      Reported r n out (.Length r.target.url (alloc.vec.Vec.len text)) →
      Reply l g n r room text units todo (missing l) g out units todo
  | aggregate {out} : text.val.length ≤ 2097152 →
      ¬ l.state.aggregate.val + text.val.length ≤ l.limits.aggregate.val →
      Reported r n out (.Aggregate r.target.url (alloc.vec.Vec.len text)
        (charged l (alloc.vec.Vec.len text)).state.aggregate l.limits.aggregate false) →
      Reply l g n r room text units todo (missing l) g out units todo
  | invalid {s v out} : Saved l g r room text s v → s.tree.diagnostics.errors.val ≠ 0 →
      Reported r n out (.Invalid (next l)) →
      Reply l g n r room text units todo (missing (logged l text v)) g out units todo
  | deep {s v mid out} : Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 →
      ¬ within s room.height → Relayed r (next l) s.tree.diagnostics n mid →
      Reported r mid out (.Nested r.target.url) →
      Reply l g n r room text units todo (missing (logged l text v)) g out units todo
  | entered {s v out h root a left held} {k : Loader} {xs : Sites} :
      Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 → within s room.height →
      Placed (next l) s g h root a left → Lowering.Prepared (tag h (next l) root a) left →
      Relayed r (next l) s.tree.diagnostics n out → Request.held r = .ok held →
      modules.discover.sites (tag h (next l) root a) l.directive (start root) = .ok xs →
      k = Imported.entered (logged l text v) r
        (replace (logged l text v).state (next l) (installed g (next l) s root)) k.work →
      Reply l g n r room text units todo k (tag h (next l) root a) out (units ++ [next l])
        (Loading.visits (child (next l) r held) xs.val ++ .Complete r (next l) out.errors :: todo)

def Enough (l : Loader) (g : graph.Graph) (r : Request) (room : Room) (text : Text)
    (todo : List Step) : Prop :=
  ∀ s v, Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 → within s room.height →
    ∃ left, Lowering.Prepared g (Lowering.allocationCount s.tree + left) ∧
      g.links.val.length + s.tree.tree.links.val.length ≤ Usize.max ∧
      ∀ h root a, Placed (next l) s g h root a left → ∃ xs : Sites,
        modules.discover.sites (tag h (next l) root a) l.directive (start root) = .ok xs ∧
        todo.length + 1 + xs.val.length ≤ Usize.max

def Responds (rs : List Resource) (base : graph.Graph) (l : Loader) (g : graph.Graph)
    (n : reports.Reports) (r : Request) (room : Room) (text : Text)
    (units : List graph.Unit) (todo : List Step) : Prop :=
  ∃ k h out ids tasks,
    Loader.accept l g n r room (alloc.vec.Vec.deref text) = .ok (k,h,out) ∧
    Reply l g n r room text units todo k h out ids tasks ∧
    Files rs l.capacity l.profile base k.state h ids ∧ Stack k.work tasks

end RustM4.SourceImage.Imported
