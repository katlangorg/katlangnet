import Proofs.M4.ChildOrder
import Proofs.M4.Schedule

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Node} {p : prelude.Prelude}
variable {w : Work} {ts : List scope.Task} {r old : scope.Occurrence}
variable {l : scope.Level} {e : graph.Expression} {next : scope.Task}

private theorem position (s : scope.Scopes) (n : graph.Node) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (Option scope.Occurrence))
      s.sites.slice n = .ok (s.sites.val[n.val]?,s.sites.slice.set_opt n) :=
  RustM3.update _ _

theorem revisited (p : prelude.Prelude) (w : Work) (g : graph.Graph)
    (r : scope.Occurrence) (known : s.sites.val[n.val]? = some (some old)) :
    scope.Builder.visit ⟨s,w,p⟩ g n r = .ok ⟨s,w,p⟩ := by
  have eq : RustM3.write s.sites n (some old) = s.sites := by
    apply alloc.vec.Vec.ext
    rw [RustM3.write_val]
    obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp known
    rw [←h,List.set_getElem_self]
  simp [scope.Builder.visit,lift,alloc.vec.Vec.deref_mut,position s n,known,
    core.option.Option.is_some]
  unfold RustM3.write at eq
  rw [eq]

def visited (s : scope.Scopes) (n : graph.Node) (r : scope.Occurrence) :=
  {s with sites := RustM3.write s.sites n (some r)}

def attach (s : scope.Scopes) (n : graph.Node) (r : scope.Occurrence)
    (l : scope.Level) (v : Vec graph.Node) :=
  locate (visited s n r) r.owner {l with occurrences := v}

set_option maxHeartbeats 850000 in
theorem visit (read : g.nodes.val[n.val]? = some e)
    (fresh : s.sites.val[n.val]? = some none)
    (owner : s.levels.val[r.owner.val]? = some l)
    (nextAt : continues g p n r e.term = some next) (stack : Stack w ts)
    (room : ts.length < Usize.max) (space : l.occurrences.val.length < Usize.max) :
    ∃ z v, scope.Builder.visit ⟨s,w,p⟩ g n r = .ok ⟨attach s n r l v,z,p⟩ ∧
      v.val = l.occurrences.val ++ [n] ∧ Stack z (next::ts) := by
  obtain ⟨v,push,eq⟩ := RustM2.push l.occurrences n space
  obtain ⟨z,put,stack'⟩ := stack.push next room
  have write := edit (s := visited s n r) owner
  have get := (Admit.expr_iff g _ _).mpr read
  refine ⟨z,v,?_,eq,stack'⟩
  unfold visited RustM3.write at write
  simp [scope.Builder.visit,lift,alloc.vec.Vec.deref_mut,position s n,fresh,
    core.option.Option.is_some,write,push,get]
  cases term : e.term <;> simp [continues,term] at nextAt
  all_goals try (subst next; simp [put,attach,visited,RustM3.write])
  obtain ⟨a,blockAt,entry⟩ := nextAt
  have body := (Admit.body_iff g _ _).mpr blockAt
  subst next
  unfold below at put
  cases h : r.in_open <;> simp [h] at put <;>
    simp [scope.Builder.begin,body,put,attach,visited,RustM3.write]

end RustM4.Ownership
