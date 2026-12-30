import Proofs.M4.FlagTraversal

/-! Obtain the fixed-list scan's traversal premise from actual
scope origins. The seed and work scans can change the flags used
by this scan, but cannot reorder its parents or occurrences. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership scope.deferred

variable {g : graph.Graph} {s t u : scope.Scopes} {p : prelude.Prelude}
  {root : Option graph.Instance}

private theorem transport (old : FlagOrder g s s.order.val) (order : t.order = s.order)
    (parents : t.levels.val.map (·.parent) = s.levels.val.map (·.parent)) :
    FlagOrder g t t.order.val := by
  rw [order]
  apply old.transfer
  · simpa only [List.length_map] using congrArg List.length parents
  intro k _
  have eq := congrArg (fun xs => xs[k.val]?) parents
  simp only [List.getElem?_map] at eq
  unfold outgoing
  cases left : t.levels.val[k.val]? <;> cases right : s.levels.val[k.val]? <;>
    rw [left,right] at eq <;> exact congrArg Option.join eq

private theorem parent_map {xs ys : List scope.Level}
    (flags : List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) xs ys) :
    ys.map (·.parent) = xs.map (·.parent) := by
  induction flags with
  | nil => rfl
  | cons eq _ ih => rw [List.map_cons,List.map_cons,eq,ih]

theorem FlagOrder.kept (old : FlagOrder g s s.order.val) (same : Deferred.Preserved s t) :
    FlagOrder g t t.order.val :=
  transport old same.order (parent_map same.flags)

theorem FlagOrder.origins (origin : Completion.ScopeOrigins g p root s) :
    FlagOrder g s s.order.val := by
  obtain ⟨_,_,u,t,data,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := origin
  refine transport (s := t) ?_ order (parent_map flags)
  cases root with
  | none =>
    change t = u at history
    rw [history,start.order]
    exact .nil
  | some i =>
    obtain ⟨_,_,path⟩ := history
    exact .traversal start data path

def seeded (s : scope.Scopes) (c : Clause) :=
  (s.levels,s.order,s.earlier,s.start,s.regions,s.unused,s.sites,s.properties,
    s.captures,s.inferred,s.excluded,s.indexed,s.module_reads,c)

theorem finish {d c start} (origin : Completion.ScopeOrigins g p root s)
    (fresh : Clause.new = .ok start)
    (scan : Scopes.inspect_loop0 s g d start 0#usize = .ok (seeded t c))
    (kept : Deferred.Preserved s t)
    (work : Scopes.inspect_loop1 t g c = .ok u) :
    ∃ v, Scopes.inspect s g d = .ok v ∧ Deferred.Preserved s v ∧
      Classified g u v u.order.val := by
  have previous := Deferred.Tables.work s g t c kept u work
  have order := (FlagOrder.origins origin).kept previous
  obtain ⟨v,flags,_,final⟩ := fixed_lists (j := 0#usize) (by simp) order
  have made : Scopes.inspect s g d = .ok v := by
    rw [Scopes.inspect,fresh,bind_ok,scan]
    simp only [seeded,bind_ok,uncurry_apply_pair,work,flags,output]
  exact ⟨v,made,Deferred.Tables.inspect s g d (.refl _) _ made,final⟩

end RustM4.FixedMiss
