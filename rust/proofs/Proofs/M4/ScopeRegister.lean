import Proofs.M4.MarkHead
import Proofs.M4.RowOrder
import Proofs.M4.PropertyIndex

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {owner : graph.Instance}
variable {l : scope.Level} {id : graph.Patterns} {a : graph.Algorithm}
variable {b : Bool}

def locate (s : scope.Scopes) (owner : graph.Instance) (l : scope.Level) : scope.Scopes :=
  {s with levels := RustM3.write s.levels owner l}

theorem edit (read : s.levels.val[owner.val]? = some l) :
    scope.Scopes.edit s owner = .ok (l,locate s owner) := by
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice owner =
      .ok (s.levels.val[owner.val]?,s.levels.slice.set_opt owner) := RustM3.update _ _
  simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,changeAt,read]
  rfl

def putLevel (l : scope.Level) (parent : Option graph.Instance) (how : scope.Ingress)
    (id : graph.Patterns) := {l with parent, ingress := some how, signature := id}

theorem found_members {ms : List graph.Member} {counts : List Nat}
    (h : List.Forall₂ (HolderCost g) ms counts) (m : graph.Member) (mem : m ∈ ms) :
    ∃ p, g.members.val[m.val]? = some p := by
  induction h with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨_,_,p,_⟩ := h
      exact ⟨_,p⟩
    exact ih later

theorem register_at {parent : Option graph.Instance} {how : scope.Ingress}
    {v : Vec scope.Row} {t : scope.Index graph.Member}
    (read : s.levels.val[owner.val]? = some l)
    (body : g.bodies.val[owner.val]? = some a)
    (rows : scope.Level.rows (putLevel l parent how id) g owner =
      .ok {putLevel l parent how id with written := v})
    (properties : scope.Scopes.register_loop ⟨alloc.vec.Vec.deref a.properties,0⟩
        (locate s owner {putLevel l parent how id with written := v}) g owner =
      .ok {locate s owner {putLevel l parent how id with written := v} with properties := t})
    (known : s.indexed.val[id.val]? = some b) :
    scope.Scopes.register s g owner parent how id =
      mark {locate s owner {putLevel l parent how id with written := v} with properties := t}
        g id b := by
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) s.indexed.slice id =
      .ok (s.indexed.val[id.val]?,s.indexed.slice.set_opt id) := RustM3.update _ _
  have same (r : scope.Level) : (locate s owner r).indexed = s.indexed := rfl
  unfold putLevel at rows properties ⊢
  cases b <;> simp [scope.Scopes.register,edit read,rows,(Admit.body_iff g _ _).mpr body,
    core.slice.Slice.iter,properties,lift,alloc.vec.Vec.deref_mut,same,changeAt,known,mark,flag]
  all_goals rfl

end RustM4.Ownership
