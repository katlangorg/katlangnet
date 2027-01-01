import Proofs.M4.SourceScheduledReportsBudget
import Proofs.M4.SourceChoosingTour

/-! What the detection walk puts aside at a body. The bodies that it
declares, the blocks in its opens and its rows are stored, and the sizes of
the program bound their number. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {i : graph.Instance}
  {n : graph.Node}

private theorem named_loop (members : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length) :
    ∀ (xs : List graph.Member) (it : Iter graph.Member) (v : alloc.vec.Vec scope.Inner), Rest it xs →
      (∀ m ∈ xs, m.val < g.members.val.length) →
      (∀ x ∈ v.val, x.body.val < g.bodies.val.length) → v.val.length + xs.length ≤ Usize.max →
      scope.named_loop it g v ⦃ w => w.val.length ≤ v.val.length + xs.length ∧
        ∀ x ∈ w.val, x.body.val < g.bodies.val.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _ low _
    rw [scope.named_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,low⟩
  | cons m xs ih =>
    intro it v rest stored low room
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [List.length_cons] at room
    have here := stored m List.mem_cons_self
    have inside := members _ (List.getElem_mem here)
    rw [scope.named_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [(Admit.property_iff ..).mpr (List.getElem?_eq_getElem here),bind_ok,
      (Admit.body_iff ..).mpr (List.getElem?_eq_getElem inside),bind_ok]
    refine via (fun z : Iter graph.Member × Bool => z.1 = next) ?_ ?_
    · split
      · exact returns rfl rfl
      · refine via (fun _ : Bool => True) (by choices) (fun _ _ => returns rfl rfl)
    rintro ⟨it2,b⟩ rfl
    simp only [uncurry_apply_pair]
    have on := fun w a b => ih it2 w later (fun x hit => stored x (List.mem_cons_of_mem _ hit)) a b
    split
    · obtain ⟨w,run,few,all⟩ := finishes (on v low (by omega))
      exact returns run ⟨by rw [List.length_cons]; omega,all⟩
    · obtain ⟨w,put,eq⟩ := RustM2.push v
        ({ body := g.members.val[m.val].body, site := g.members.val[m.val].site } : scope.Inner) (by omega)
      rw [put,bind_ok]
      have size : w.val.length = v.val.length + 1 := by simp [eq]
      obtain ⟨z,run,few,all⟩ := finishes (on w (by
        intro x hit
        rw [eq] at hit
        rcases List.mem_append.mp hit with old | new
        · exact low x old
        · rw [List.mem_singleton.mp new]
          exact inside) (by omega))
      exact returns run ⟨by rw [List.length_cons]; omega,all⟩

private theorem declared_loop : ∀ (xs : List graph.Arm) (it : Iter graph.Arm)
    (v : alloc.vec.Vec scope.Inner), Rest it xs →
      (∀ a ∈ xs, a.body.val < g.bodies.val.length) →
      (∀ x ∈ v.val, x.body.val < g.bodies.val.length) → v.val.length + xs.length ≤ Usize.max →
      scope.declared_loop it v ⦃ w => w.val.length ≤ v.val.length + xs.length ∧
        ∀ x ∈ w.val, x.body.val < g.bodies.val.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest _ low _
    rw [scope.declared_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,low⟩
  | cons a xs ih =>
    intro it v rest stored low room
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [List.length_cons] at room
    have inside := stored a List.mem_cons_self
    rw [scope.declared_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨w,put,eq⟩ := RustM2.push v ({ body := a.body, site := none } : scope.Inner) (by omega)
    rw [put,bind_ok]
    have size : w.val.length = v.val.length + 1 := by simp [eq]
    obtain ⟨z,run,few,all⟩ := finishes (ih next w later
      (fun x hit => stored x (List.mem_cons_of_mem _ hit)) (by
        intro x hit
        rw [eq] at hit
        rcases List.mem_append.mp hit with old | new
        · exact low x old
        · rw [List.mem_singleton.mp new]
          exact inside) (by omega))
    exact returns run ⟨by rw [List.length_cons]; omega,all⟩

/-- The bodies that a body declares. -/
theorem declared_runs (members : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length)
    {a : graph.Algorithm} (read : g.bodies.val[i.val]? = some a)
    (properties : ∀ m ∈ a.properties.val, m.val < g.members.val.length)
    (arms : ∀ x ∈ a.arms.val, x.body.val < g.bodies.val.length)
    (room : a.properties.val.length + a.arms.val.length ≤ Usize.max) :
    scope.declared g i ⦃ v => v.val.length ≤ a.properties.val.length + a.arms.val.length ∧
      ∀ x ∈ v.val, x.body.val < g.bodies.val.length ⦄ := by
  unfold scope.declared scope.named
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  dsimp only
  refine via (fun v : alloc.vec.Vec scope.Inner => v.val.length ≤ a.properties.val.length ∧
    ∀ x ∈ v.val, x.body.val < g.bodies.val.length) ?_ (fun v ok => ?_)
  · refine via _ (iter_runs a.properties) (fun it rest => ?_)
    have := named_loop members _ it (alloc.vec.Vec.new scope.Inner) rest properties (by simp) (by simp)
    simpa using this
  · rw [bind_ok]
    refine via _ (iter_runs a.arms) (fun it rest => ?_)
    obtain ⟨w,run,few,all⟩ := finishes (declared_loop _ it v rest arms ok.2 (by omega))
    exact returns run ⟨by omega,all⟩

private theorem opened_loop (v : Sight g p s f) : ∀ (xs : List graph.Node) (it : Iter graph.Node)
    (out : alloc.vec.Vec scope.Inner), Rest it xs → (∀ n ∈ xs, Written g n) →
      (∀ x ∈ out.val, x.body.val < g.bodies.val.length) → out.val.length + xs.length ≤ Usize.max →
      scope.Scopes.opened_loop it s p out ⦃ w => w.val.length ≤ out.val.length + xs.length ∧
        ∀ x ∈ w.val, x.body.val < g.bodies.val.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ low _
    rw [scope.Scopes.opened_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,low⟩
  | cons n xs ih =>
    intro it out rest stored low room
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [List.length_cons] at room
    have on := fun w a b => ih next w later (fun x hit => stored x (List.mem_cons_of_mem _ hit)) a b
    have stay : scope.Scopes.opened_loop next s p out ⦃ w =>
        w.val.length ≤ out.val.length + (n::xs).length ∧
          ∀ x ∈ w.val, x.body.val < g.bodies.val.length ⦄ := by
      obtain ⟨w,run,few,all⟩ := finishes (on out low (by omega))
      exact returns run ⟨by rw [List.length_cons]; omega,all⟩
    rw [scope.Scopes.opened_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (v.expr (stored n List.mem_cons_self)) (fun e ok => ?_)
    cases term : e.term
    case Block body =>
      have inside : body.val < g.bodies.val.length := by
        have := ok.2
        rw [term] at this
        exact this
      dsimp only
      refine via _ (site_runs s n) (fun o _ => ?_)
      refine via (fun z : Iter graph.Node × Bool => z.1 = next) ?_ ?_
      · split
        · exact returns rfl rfl
        · refine via (fun _ : Bool => True) (by choices) (fun _ _ => returns rfl rfl)
      rintro ⟨it2,b⟩ rfl
      simp only [uncurry_apply_pair]
      split
      · obtain ⟨w,put,eq⟩ := RustM2.push out ({ body, site := e.site } : scope.Inner) (by omega)
        rw [put,bind_ok]
        have size : w.val.length = out.val.length + 1 := by simp [eq]
        obtain ⟨z,run,few,all⟩ := finishes (on w (by
          intro x hit
          rw [eq] at hit
          rcases List.mem_append.mp hit with old | new
          · exact low x old
          · rw [List.mem_singleton.mp new]
            exact inside) (by omega))
        exact returns run ⟨by rw [List.length_cons]; omega,all⟩
      · exact stay
    all_goals exact stay

/-- The blocks that the opens of a body hold. -/
theorem Sight.opens_runs (v : Sight g p s f) (low : i.val < g.bodies.val.length) :
    scope.Scopes.opened s p i ⦃ w => ∃ l, s.levels.val[i.val]? = some l ∧
      w.val.length ≤ l.occurrences.val.length ∧
      ∀ x ∈ w.val, x.body.val < g.bodies.val.length ⦄ := by
  obtain ⟨l,read⟩ : ∃ l, s.levels.val[i.val]? = some l :=
    ⟨_,List.getElem?_eq_getElem (v.ground.levels ▸ low)⟩
  unfold scope.Scopes.opened
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  dsimp only
  refine via _ (iter_runs _) (fun it rest => ?_)
  obtain ⟨w,run,few,all⟩ := finishes (opened_loop v _ it (alloc.vec.Vec.new scope.Inner) rest
    (v.ground.occurrences _ (List.mem_of_getElem? read)) (by simp) (by
      simp))
  exact returns run ⟨_,read,by simpa using few,all⟩

end RustM4.Configured.SourceScheduledReports
