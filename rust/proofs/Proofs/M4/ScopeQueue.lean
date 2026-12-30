import Proofs.M4.ScopeSchedule

/-! Address and ancestry invariants for the actual pending work.
They hold before every transition, including a revisit of a body
or a child list. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

def LocatedWork (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes)
    (xs : Jobs) : Prop :=
  hasParent s p.owner ∧ ∀ x ∈ xs, Anchored g s x

private theorem next (links : Edges g) {x}
    (root : hasParent s p.owner) (current : Anchored g s (.Visit n r))
    (seenAt : s.sites.val[n.val]? = some (some r))
    (step : continues g p n r q.term = some x) : Anchored g s x := by
  unfold continues at step
  split at step
  · obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp step
    have bound := (List.getElem?_eq_some_iff.mp body).choose
    have fields := links.entries _ (List.mem_of_getElem? body)
    unfold below
    split
    · exact ⟨bound,fields.2.2.1,root,r,seenAt,current.2⟩
    exact ⟨bound,fields.2.2.1,current.2,trivial⟩
  cases Option.some.inj step
  exact current

theorem LocatedWork.after (links : Edges g) {x ys}
    (initial : LocatedWork g p s (x::ts)) (step : Event g p s ts x t ys) :
    LocatedWork g p t ys := by
  obtain ⟨root,all⟩ := initial
  obtain ⟨task,rest⟩ := List.forall_mem_cons.mp all
  cases step with
  | shared | present | last => exact ⟨root,rest⟩
  | openLevel slot _ registered =>
    obtain ⟨keep,entered⟩ := registered.retains slot
    obtain ⟨_,_,_,_,_,_,written,assigned⟩ := registered.placed
    refine ⟨keep.levels _ root,?_⟩
    intro x hit
    rcases List.mem_append.mp hit with now|later
    · exact assigned_tasks links slot.body written assigned entered
        (keep.levels _ task.2.2.1) _ now
    exact keep.move (rest _ later)
  | occurrence _ vacant here follow record =>
    have keep := record.retains vacant here
    refine ⟨keep.levels _ root,List.forall_mem_cons.mpr ⟨?_,fun _ h => keep.move (rest _ h)⟩⟩
    exact next links (keep.levels _ root) (keep.move task)
      (by rw [record.sites,List.getElem?_set_self (List.getElem?_eq_some_iff.mp vacant).choose])
      follow
  | @child _ _ _ child pos _ _ _ read order index _ =>
    have low := child_address links read order (List.mem_of_getElem? index)
    have equal : (address (child,pos)).1 = child := by cases pos <;> rfl
    rw [equal] at low
    refine ⟨root,?_⟩
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨⟨low,task.2⟩,task,rest⟩

theorem Prefix.located (links : Edges g) {xs ys} (path : Prefix g p s xs t ys)
    (start : LocatedWork g p s xs) : LocatedWork g p t ys := by
  induction path with
  | refl => exact start
  | next _ step ih => exact ih.after links step

end RustM4.Ownership
