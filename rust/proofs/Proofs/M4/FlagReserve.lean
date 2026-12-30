import Proofs.M4.FlagLevels

/-! No caller-supplied allowance for the seed scan. Count each
enrolled owner against its own position in the vector. Occurrences
come from the unique site census and splices from traversal space. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
  {root : Option graph.Instance}

private theorem fees_le {α} (cost : α → Nat) (xs : List α) (ids : List graph.Instance)
    (once : (ids.map (·.val)).Nodup) (bound : ∀ i ∈ ids.map (·.val), i < xs.length) :
    fees cost xs ids ≤ total cost xs := by
  have fit : (ids.map (·.val)).Subperm (List.range xs.length) :=
    once.subperm fun i mem => List.mem_range.mpr (bound i mem)
  apply (subcost fit (fun i => (xs[i]?.map cost).getD 0)).trans
  apply Nat.le_of_eq
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj _
  have low : j < xs.length := by simpa using hj
  simp [List.getElem?_eq_getElem low]

private theorem counts {xs ys : List scope.Level}
    (flags : List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) xs ys) :
    ys.map occurrences = xs.map occurrences := by
  induction flags with
  | nil => rfl
  | cons eq _ ih => rw [List.map_cons,List.map_cons,eq,ih]; rfl

theorem reserves (origin : Completion.ScopeOrigins g p root s) (room : StackSpace g) :
    (∀ i ∈ s.order.val, i.val < g.bodies.val.length) ∧
    fees occurrences s.levels.val s.order.val ≤ g.nodes.val.length ∧
    fees (bodyCost g) g.bodies.val s.order.val ≤ Usize.max := by
  obtain ⟨_,_,u,t,data,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := origin
  have spent : Paid g p t ∧ Census g t := by
    cases root with
    | none =>
      change t = u at history
      rw [history]
      exact ⟨start.paid data,start.census⟩
    | some i =>
      obtain ⟨_,_,trace⟩ := history
      exact ⟨trace.paid (start.paid data),trace.census start.census⟩
  obtain ⟨paid,census⟩ := spent
  have once := paid.once.tail.tail
  have bound (i) (mem : i ∈ t.order.val.map (·.val)) : i < g.bodies.val.length :=
    paid.bound i (.tail _ (.tail _ mem))
  have eq := counts flags
  have width := congrArg List.length eq
  simp only [List.length_map,census.levels] at width
  rw [order]
  refine ⟨fun i mem => bound _ (List.mem_map.mpr ⟨i,mem,rfl⟩),?_,?_⟩
  · apply (fees_le occurrences s.levels.val _ once (by rw [width]; exact bound)).trans
    rw [total,eq]
    exact (Nat.le_add_right _ _).trans_eq census.visits
  apply (fees_le (bodyCost g) g.bodies.val _ once bound).trans
  exact (Nat.le_add_left _ _).trans room

theorem seed_scan (links : Edges g) (safe : Configured.Absent.Readable g)
    (routes : Routes g s) (origin : Completion.ScopeOrigins g p root s)
    (room : StackSpace g) (d : graph.Name) :
    ∃ start t c, Clause.new = .ok start ∧
      Scopes.inspect_loop0 s g d start 0#usize = .ok (seeded t c) ∧
      Deferred.Preserved s t ∧ Routes g t ∧ Seeded c g.nodes.val.length Usize.max := by
  obtain ⟨bound,ns,bs⟩ := reserves origin room
  have le : g.nodes.val.length ≤ Usize.max := g.nodes.property
  obtain ⟨start,fresh,ok⟩ := fresh_clause
  obtain ⟨v,c,run,enough⟩ := ok.levels (j := 0#usize) links safe routes d (by simp) bound
    (by simpa using ns.trans le) (by simpa using bs)
  refine ⟨start,{s with unused := v},c,fresh,run,(Deferred.Preserved.refl s).aux rfl,
    routes.unused v,enough.more ?_ ?_⟩
  · simpa using ns
  simpa using bs

end RustM4.FixedMiss
