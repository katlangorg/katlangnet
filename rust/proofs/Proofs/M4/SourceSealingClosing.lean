import Proofs.M4.SourceSealingRuns
import Proofs.M4.SourceSealingFlags

/-! Closing keeps the demands of the uses, and a marker that it writes is stored. This holds for
every run that returns, so no state is needed. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root Runs

variable {g : graph.Graph} {c d e : signature.Selection} {y z : signature.System}

/-- Every use has the demand of an earlier use. Its marker is the one of that use, or it is stored. The
signatures and the answers stay. -/
structure Rewalked (g : graph.Graph) (c d : signature.Selection) : Prop where
  signatures : d.system.signatures = c.system.signatures
  answers : d.answers = c.answers
  uses : ∀ x ∈ d.system.uses.val, ∃ z ∈ c.system.uses.val, x.demand = z.demand ∧
    (x.marker = z.marker ∨ ∀ i, x.marker = some i → i.val < g.members.val.length)

theorem Rewalked.same (signatures : d.system.signatures = c.system.signatures) (answers : d.answers = c.answers)
    (uses : d.system.uses = c.system.uses) : Rewalked g c d :=
  ⟨signatures,answers,fun x h => ⟨x,uses ▸ h,rfl,.inl rfl⟩⟩

theorem Rewalked.trans (a : Rewalked g c d) (b : Rewalked g d e) : Rewalked g c e := by
  refine ⟨b.1.trans a.1,b.2.trans a.2,fun x h => ?_⟩
  obtain ⟨v,hv,demand,marker⟩ := b.3 x h
  obtain ⟨w,hw,demand',marker'⟩ := a.3 v hv
  refine ⟨w,hw,demand.trans demand',?_⟩
  rcases marker with same | low
  · rcases marker' with same' | low
    · exact .inl (same.trans same')
    · exact .inr fun i h => low i (same ▸ h)
  · exact .inr low

instance : Chained (Rewalked g) := ⟨Rewalked.trans⟩

theorem Rewalked.neat (h : Rewalked g c d) (neat : ∀ x ∈ c.system.uses.val, Neat g x) :
    ∀ x ∈ d.system.uses.val, Neat g x := by
  intro x hx
  obtain ⟨z,hz,demand,marker⟩ := h.uses x hx
  have old := neat z hz
  refine ⟨fun i hi => ?_,fun q hq => old.2 q (demand ▸ hq)⟩
  rcases marker with same | low
  · exact old.1 i (same ▸ hi)
  · exact low i hi

local macro "close_step" : tactic => `(tactic| first
  | (apply finished; exact .same rfl rfl rfl)
  | run_step)

private theorem blocks_tells (c g r n m) : Tells (Rewalked g) c (signature.roles.Selection.blocks c g r n m) := by
  unfold signature.roles.Selection.blocks
  repeat' close_step

private theorem lifts_tells (c g r n m) : Tells (Rewalked g) c (signature.roles.Selection.lifts c g r n m) := by
  unfold signature.roles.Selection.lifts
  repeat' first | apply blocks_tells | close_step

private theorem breaks_tells (c g r n p m) :
    Tells (Rewalked g) c (signature.roles.Selection.breaks_positions c g r n p m) := by
  unfold signature.roles.Selection.breaks_positions
  repeat' first | apply lifts_tells | close_step

private theorem receiver_tells (c g r n p b m) :
    Tells (Rewalked g) c (signature.roles.Selection.receiver_known c g r n p b m) := by
  unfold signature.roles.Selection.receiver_known
  repeat' first | apply breaks_tells | close_step

private theorem edge_tells (c g r n q p m) : Tells (Rewalked g) c (signature.roles.Selection.edge c g r n q p m) := by
  unfold signature.roles.Selection.edge
  repeat' first | apply receiver_tells | close_step

/-- The member of a marker was read. -/
private theorem marker_ran {r : signature.roles.References} {n : graph.Node} {o : Option graph.Member}
    (run : signature.roles.References.marker_of r g n = .ok o) : ∀ i, o = some i → i.val < g.members.val.length := by
  have read : ∀ {m p} {b : Bool} {q : Option graph.Member}, graph.Graph.property g m = .ok p →
      (if b = true then .ok (some m) else .ok none : Result (Option graph.Member)) = .ok q →
      ∀ i, q = some i → i.val < g.members.val.length := by
    intro m p b q ask last i same
    have low := (List.getElem?_eq_some_iff.mp ((Admit.property_iff g m p).mp ask)).1
    split at last <;> cases Result.ok_injective last
    · cases same; exact low
    · cases same
  have tail : ∀ {f : graph.Node} {q : Option graph.Member},
      (do
        let o1 ← signature.roles.References.declaration r g f
        match o1 with
        | none => .ok none
        | some m =>
          let p ← graph.Graph.property g m
          if core.option.Option.is_some p.marker = true then .ok o1 else .ok none) = .ok q →
      ∀ i, q = some i → i.val < g.members.val.length := by
    intro f q go
    obtain ⟨o1,_,go⟩ := returned go
    cases o1 with
    | none => cases Result.ok_injective go; intro i h; cases h
    | some m =>
      obtain ⟨p,ask,go⟩ := returned go
      exact read ask go
  have called : ∀ {raw : graph.Node} {q : Option graph.Member},
      (do
        let callee ← «structure».order.Facts.invoked r.facts g raw
        match callee with
        | none => .ok none
        | some f =>
          let o1 ← signature.roles.References.declaration r g f
          match o1 with
          | none => .ok none
          | some m =>
            let p ← graph.Graph.property g m
            if core.option.Option.is_some p.marker = true then .ok o1 else .ok none) = .ok q →
      ∀ i, q = some i → i.val < g.members.val.length := by
    intro raw q go
    obtain ⟨callee,_,go⟩ := returned go
    cases callee with
    | none => cases Result.ok_injective go; intro i h; cases h
    | some f => exact tail go
  unfold signature.roles.References.marker_of at run
  obtain ⟨s,_,run⟩ := returned run
  cases s with
  | none => cases Result.ok_injective run; intro i h; cases h
  | some raw =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      dsimp only at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          exact tail run
        · exact called run
      · exact called run
    · exact called run

section Visit

variable {β : Type} [Leaves β] {n : graph.Node} {r : signature.roles.References}

private theorem marker_then {k : Option graph.Member → Result β}
    (next : ∀ o, (∀ i, o = some i → i.val < g.members.val.length) → Tells (Rewalked g) c (k o)) :
    Tells (Rewalked g) c (Aeneas.Std.bind (signature.roles.References.marker_of r g n) k) := by
  intro v run
  obtain ⟨o,ask,last⟩ := returned run
  exact next o (marker_ran ask) v last

/-- One use is read, and what is written there keeps its demand. -/
private theorem at_then {k : signature.Use × (signature.Use → signature.System) → Result β}
    (next : ∀ u back, (∀ v, v.demand = u.demand →
      (v.marker = u.marker ∨ ∀ i, v.marker = some i → i.val < g.members.val.length) →
      Rewalked g c {c with system := back v}) → Tells (Rewalked g) c (k (u,back))) :
    Tells (Rewalked g) c (Aeneas.Std.bind (signature.System.at c.system n) k) := by
  intro v run
  obtain ⟨⟨u,back⟩,ask,last⟩ := returned run
  obtain ⟨read,rfl⟩ := at_ran ask
  refine next u (fun v => {c.system with uses := RustM3.write c.system.uses n v})
    (fun v demand marker => ⟨rfl,rfl,fun x h => ?_⟩) v last
  dsimp only at h
  rw [RustM3.write_val] at h
  rcases List.mem_or_eq_of_mem_set h with old | rfl
  · exact ⟨x,old,rfl,.inl rfl⟩
  · exact ⟨u,List.mem_of_getElem? read,demand,marker⟩

private theorem edge_then {q : graph.Node} {p : graph.Node × Option graph.Rows} {m : budget.Meter}
    {k : signature.roles.Edge × signature.Selection × budget.Meter → Result β} (start : Rewalked g c d)
    (next : ∀ x, Tells (Rewalked g) (Leaves.last x) (k x)) :
    Tells (Rewalked g) c (Aeneas.Std.bind (signature.roles.Selection.edge d g r n q p m) k) :=
  moved start (on (edge_tells _ _ _ _ _ _ _) next)

private theorem visit_tells (c g r n p stack m) :
    Tells (Rewalked g) c (signature.roles.Selection.visit c g r n p stack m) := by
  unfold signature.roles.Selection.visit
  repeat' first
    | apply blocks_tells
    | (apply marker_then; intro o stored)
    | (apply at_then; intro u back wrote)
    | (apply finished; first | exact wrote _ rfl (.inr stored) | exact wrote _ rfl (.inl rfl))
    | (apply edge_then; (focus exact wrote _ rfl (.inr stored)); port_arg)
    | close_step

end Visit

private theorem walk_loop_tells (g s f t) : ∀ pending c order m,
    Tells (Rewalked g) c (signature.roles.Selection.walk_loop pending c g s f t order m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ pending c order m, Tells (Rewalked g) c (loop pending c order m))
  · frame_admissible
  · intro loop ih pending c order m
    dsimp only
    repeat' first | apply ih | apply breaks_tells | apply visit_tells | close_step

theorem walk_closed (c g r p order m) :
    Tells (Rewalked g) c (signature.roles.Selection.walk c g r p order m) := by
  unfold signature.roles.Selection.walk
  repeat' first | apply walk_loop_tells | close_step

end RustM4.Configured.SourceSealing
