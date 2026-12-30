import Proofs.M4.IdleNames
import Proofs.M4.Outer

/-! No row can act as a forwarding reference before a root
is scheduled. Only the two native namespaces have ingress.
Summary construction still visits every body and its opens. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes}
  {base math a : graph.Algorithm} {i : graph.Instance}

structure Quiet (g : graph.Graph) (s : scope.Scopes) : Prop where
  levels : s.levels.val.length = g.bodies.val.length
  absent : ∀ i : graph.Instance, ∀ a, g.bodies.val[i.val]? = some a →
    a.kind = .Inferred → ∃ l, s.levels.val[i.val]? = some l ∧ l.ingress = none
  opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length

theorem quiet (top : Namespace g base) (group : Namespace g math)
    (data : Outer g p base math) (init : Ambient s g p base math)
    (opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length) : Quiet g s := by
  refine ⟨init.size,?_,opens⟩
  intro i a read inferred
  have one : p.owner.val ≠ i.val := by
    intro same
    have eq := UScalar.eq_of_val_eq same
    subst i
    have value := Option.some.inj (read.symm.trans data.bindings.1)
    rw [value,top.kind] at inferred
    contradiction
  have two : p.math.val ≠ i.val := by
    intro same
    have eq := UScalar.eq_of_val_eq same
    subst i
    have value := Option.some.inj (read.symm.trans data.module.1)
    rw [value,group.kind] at inferred
    contradiction
  have low := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨_,_,shape⟩ := init.shape
  exact ⟨vacant,by simp [shape,one,two,low],rfl⟩

theorem Quiet.no_row (q : Quiet g s) (read : g.bodies.val[i.val]? = some a) :
    «structure».lone_row g s i = .ok none := by
  have stored := (Admit.body_iff ..).mpr read
  by_cases inferred : a.kind = .Inferred
  · obtain ⟨l,atLevel,none⟩ := q.absent i a read inferred
    simp [«structure».lone_row,stored,scope.Scopes.level,fetch,atLevel,inferred,none]
  have low : i.val < s.levels.val.length := by
    rw [q.levels]
    exact (List.getElem?_eq_some_iff.mp read).choose
  have level : scope.Scopes.level s i = .ok s.levels.val[i.val] := by
    simp [scope.Scopes.level,fetch,List.getElem?_eq_getElem low]
  cases kind : a.kind <;> first | exact (inferred kind).elim | simp [«structure».lone_row,stored,level,kind]

theorem Quiet.summary (q : Quiet g s) (read : g.bodies.val[i.val]? = some a) :
    ∃ r, «structure».Summary.new g s i = .ok r ∧ r.row = none ∧ r.providers.val = [] := by
  have body := (Admit.body_iff ..).mpr read
  have inside := q.opens a (List.mem_of_getElem? read)
  let xs := g.rows.val[a.opens.val]
  have items : graph.Graph.bundle_items g a.opens = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,List.getElem?_eq_getElem inside,xs]
  have b : ∃ closed, core.slice.Slice.is_empty (alloc.vec.Vec.deref xs) = .ok closed := by
    unfold core.slice.Slice.is_empty
    exact ⟨_,rfl⟩
  obtain ⟨closed,check⟩ := b
  cases kind : a.kind <;>
    simp only [«structure».Summary.new,q.no_row read,bind_ok,core.option.Option.is_some,
      Option.isSome_none,Bool.false_eq_true,↓reduceIte,body,items,check,kind]
  all_goals try exact ⟨_,rfl,rfl,rfl⟩
  cases a.assignment with
  | none => simp only [bind_ok];exact ⟨_,rfl,rfl,rfl⟩
  | some d => cases d <;> simp only [bind_ok] <;> exact ⟨_,rfl,rfl,rfl⟩

end RustM4.Configured.Idle
