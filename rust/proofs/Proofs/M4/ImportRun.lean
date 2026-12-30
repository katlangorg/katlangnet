import Proofs.M4.ImportInstall
import Proofs.M4.ImportRelay

/-! Identification of the two physical writes and the completion task
in a successful Loader.parsed step. Discovery will schedule the child's
directives in front of this completion task. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 modules.acquire

def within (s : modules.source.Source) (room : Usize) :=
  ∀ height, s.tree.height = some height → ¬ height > room

def start (root : graph.Instance) : modules.discover.Start := ⟨root,false,1#usize⟩

def child (u : graph.Unit) (r : Request) (held : Usize) : Context :=
  ⟨u,core.num.Usize.saturating_add r.context.depth 1#usize,held⟩

def entered (l : Loader) (r : Request) (m : modules.source.Modules) (w : walk.Pending Step) :=
  {l with state := m,active := RustM3.write l.active r.target.index true,work := w}

variable {l k : Loader} {g h : graph.Graph} {s : modules.source.Source}
  {root : graph.Instance} {a : graph.Algorithm} {left : Nat}
  {r : Request} {u : graph.Unit} {n out : reports.Reports}
  {w : walk.Pending Step} {room held : Usize}

set_option maxHeartbeats 850000 in
theorem Placed.parsed (put : Placed u s g h root a left)
    (atUnit : Recorded l.state u s) (active : l.active.val[r.target.index.val]? = some false)
    (fits : within s room) (notes : Relayed r u s.tree.diagnostics n out)
    (push : walk.Pending.push l.work (.Complete r u out.errors) = .ok w)
    (cost : Request.held r = .ok held)
    (scan : Loader.discover (entered l r (replace l.state u (installed g u s root)) w)
      (tag h u root a) (start root) (child u r held) = .ok k) :
    Loader.parsed l g n r u room = .ok (k,tag h u root a,out) := by
  obtain ⟨back,write,save⟩ := edit atUnit
  obtain ⟨lower,_,_,found⟩ := put.appended
  obtain ⟨middle,report,dropped⟩ := notes
  have act : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
      l.active.slice r.target.index =
      .ok (some false,l.active.slice.set_opt r.target.index) := by
    have access := RustM3.update l.active r.target.index
    rwa [active] at access
  unfold Lowering.enumerated at report
  unfold entered installed tag start child RustM3.write at scan
  unfold tag
  simp only [Loader.parsed,lookup atUnit,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,uncurry_apply_pair,report]
  cases drop : s.tree.diagnostics.dropped <;> simp only [Dropped,drop] at dropped
  all_goals
    first | subst out; simp only [bind_ok,uncurry_apply_pair]
          | simp only [dropped,bind_ok,uncurry_apply_pair]
    cases ht : s.tree.height with
    | none =>
      simp only [lower,found,Lowering.edit put.atRoot,write,save,lift,alloc.vec.Vec.deref_mut,
        act,push,cost,bind_ok,uncurry_apply_pair,scan]
    | some height =>
      simp only [fits height ht,↓reduceIte,lower,found,Lowering.edit put.atRoot,write,save,
        lift,alloc.vec.Vec.deref_mut,act,push,cost,bind_ok,uncurry_apply_pair,scan]

end RustM4.SourceImage.Imported
