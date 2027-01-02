import Proofs.M4.SourceScheduledChecksShared

/-! The expression walk of the collection. The clock pays for every task
that is taken. A paid task leaves at most two operands and one list, so
the stack stays below `(k+2)*c+1`, where `k` bounds the lists and `c` the
work. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat} {Q : graph.Node → Prop}

/-- Every copy of the child loop pushes the children in order. -/
private theorem descend_steps {e : graph.Term} {xs : List Address}
    (ordered : children g e = some xs) (j : exposure.Slot)
    {P : graph.Node × exposure.Slot → Prop}
    {L : Usize → walk.Pending (graph.Node × exposure.Slot) →
      Result (walk.Pending (graph.Node × exposure.Slot))}
    (step : ∀ i w, L i w = (do
      let o ← walk.child g e i
      match o with
      | none => ok w
      | some x =>
        let (node,_) := x
        let w1 ← walk.Pending.push w (node,j)
        let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
        L i1 w1)) (all : ∀ x ∈ xs, P (x.1,j)) (top : xs.length ≤ Usize.max) (r : Nat) :
    ∀ (i : Usize) {w : walk.Pending (graph.Node × exposure.Slot)} {m : Nat},
      i.val + r = xs.length → SourceScheduledSettlement.Stack P m w → m + r ≤ Usize.max →
        L i w ⦃ z => SourceScheduledSettlement.Stack P (m+r) z ⦄ := by
  induction r with
  | zero =>
    intro i w m eq stack _
    rw [step]
    obtain ⟨o,run,at_⟩ := child_order ordered i
    rw [run,bind_ok]
    rw [List.getElem?_eq_none (by omega)] at at_
    cases o with
    | none => exact returns rfl stack
    | some x => cases at_
  | succ r ih =>
    intro i w m eq stack room
    rw [step]
    obtain ⟨o,run,at_⟩ := child_order ordered i
    rw [run,bind_ok]
    have inside : i.val < xs.length := by omega
    rw [List.getElem?_eq_getElem inside] at at_
    cases o with
    | none => cases at_
    | some x =>
      obtain ⟨node,place⟩ := x
      have same : (address (node,place)).1 = node := by unfold address; cases place <;> rfl
      have ok' : P (node,j) := by
        have one := all _ (List.getElem_mem inside)
        rw [← Option.some.inj at_,same] at one
        exact one
      dsimp only
      simp only [uncurry_apply_pair]
      go push_runs stack (by omega) ok' as z next
      simp only [lift,bind_ok]
      obtain ⟨y,last,good⟩ := finishes (ih (core.num.Usize.saturating_add i 1#usize) (w := z)
        (m := m+1) (by
          have one : (1#usize : Usize).val = 1 := rfl
          rw [RustM3.add_val _ _ (by omega)]
          omega) next (by omega))
      exact returns last (good.weaken (by omega))

/-- One step into a term adds at most `k+2` tasks. -/
theorem Mapped.descend_runs (h : Mapped p g s f map) (thin : Narrow g k)
    (v : Grows g s paths c F n) (room : n + 3 < Usize.max) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) {j : exposure.Slot} (inside : j.val < F.sets.val.length)
    {e : graph.Term} (low : Host.Storage.TermAddress g g.bodies.val.length e)
    (own : ∀ xs, children g e = some xs → ∀ x ∈ xs, Q x.1)
    {w : walk.Pending (graph.Node × exposure.Slot)} {m : Nat}
    (stack : SourceScheduledSettlement.Stack (Queued Q F) m w)
    (space : m + (k + 2) ≤ Usize.max) :
    exposure.collect.Flow.descend F g i j e w ⦃ t z => After g s paths c F (n+3) t ∧
      SourceScheduledSettlement.Stack (Queued Q t) (m+(k+2)) z ⦄ := by
  obtain ⟨xs,ordered,long,_⟩ := h.children_listed thin low
  have still := (v.weaken (Nat.le_add_right n 3)).still
  have steps := fun (L : Usize → walk.Pending (graph.Node × exposure.Slot) →
      Result (walk.Pending (graph.Node × exposure.Slot))) step =>
    descend_steps ordered j (P := Queued Q F) (L := L) step
      (fun x hit => ⟨own xs ordered x hit,inside⟩) (by omega) xs.length 0#usize (w := w) (m := m)
      (by simp) stack (by omega)
  have bundled {r : graph.Rows} (at_ : r.val < g.rows.val.length) (eq : rowed e = some r)
      {w : walk.Pending (graph.Node × exposure.Slot)} {l : Nat}
      (stack : SourceScheduledSettlement.Stack (Queued Q F) l w) (le : l ≤ m + 1) :
      exposure.collect.Flow.bundle F g i j r w ⦃ t z => After g s paths c F (n+3) t ∧
        SourceScheduledSettlement.Stack (Queued Q t) (m+(k+2)) z ⦄ := by
    obtain ⟨ys,read,long,_⟩ := h.toView.row_read thin at_
    obtain ⟨⟨t,z⟩,run,good,next⟩ := finishes
      (h.bundle_runs v room site inside read (row_own eq read own) stack long (by omega))
    exact returns run ⟨good,next.weaken (by omega)⟩
  unfold exposure.collect.Flow.descend
  cases e
  case Block id =>
    have at_ : id.val < F.sets.val.length := by
      cases low with
      | ordinary t => exact (show id.val < g.bodies.val.length from t).trans_le v.slots
    dsimp only
    go v.edge_runs (by omega) (i := id) (j := j) at_ inside as t ⟨good,_⟩
    exact returns rfl ⟨good.weaken (by omega),
      (carried stack good.size).weaken (Nat.le_add_right m (k+2))⟩
  case Capture r =>
    exact bundled (by cases low with | ordinary t => exact t) rfl stack (Nat.le_succ m)
  case List r =>
    exact bundled (by cases low with | ordinary t => exact t) rfl stack (Nat.le_succ m)
  case Call x r =>
    have at_ : r.val < g.rows.val.length := by cases low with | ordinary t => exact t.2
    obtain ⟨ys,read,_⟩ := h.toView.row_read thin at_
    dsimp only
    go push_runs stack (by omega) (y := (x,j))
      ⟨own (tagged .Callee x :: arguments ys.val) (by simp [children,read]) (tagged .Callee x)
        List.mem_cons_self,inside⟩ as z next
    exact bundled at_ rfl next le_rfl
  case Select x r =>
    have at_ : r.val < g.rows.val.length := by cases low with | ordinary t => exact t.2
    obtain ⟨ys,read,_⟩ := h.toView.row_read thin at_
    dsimp only
    go push_runs stack (by omega) (y := (x,j))
      ⟨own (tagged .Selected x :: ys.val.map (tagged .Selector)) (by simp [children,read])
        (tagged .Selected x) List.mem_cons_self,inside⟩ as z next
    exact bundled at_ rfl next le_rfl
  case Number a =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop0 i g j a w)
      (fun i w => exposure.collect.Flow.descend_loop0.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Text a b =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop1 i g j a b w)
      (fun i w => exposure.collect.Flow.descend_loop1.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Boolean a =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop2 i g j a w)
      (fun i w => exposure.collect.Flow.descend_loop2.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Empty =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop3 i g j w)
      (fun i w => exposure.collect.Flow.descend_loop3.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Read a =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop4 i g j a w)
      (fun i w => exposure.collect.Flow.descend_loop4.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Parameter a =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop5 i g j a w)
      (fun i w => exposure.collect.Flow.descend_loop5.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Hole =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop6 i g j w)
      (fun i w => exposure.collect.Flow.descend_loop6.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Grace a b d =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop7 i g j a b d w)
      (fun i w => exposure.collect.Flow.descend_loop7.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Dot a b d x y =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop8 i g j a b d x y w)
      (fun i w => exposure.collect.Flow.descend_loop8.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Spread a b =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop9 i g j a b w)
      (fun i w => exposure.collect.Flow.descend_loop9.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Unary a b =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop10 i g j a b w)
      (fun i w => exposure.collect.Flow.descend_loop10.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Binary a b d =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop11 i g j a b d w)
      (fun i w => exposure.collect.Flow.descend_loop11.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩
  case Comparison a b =>
    dsimp only
    go steps (fun i w => exposure.collect.Flow.descend_loop12 i g j a b w)
      (fun i w => exposure.collect.Flow.descend_loop12.eq_def ..) as z ok
    exact returns rfl ⟨still,ok.weaken (by omega)⟩

/-- The walk ends because every task is paid. -/
private theorem Mapped.expression_steps (h : Mapped p g s f map) (thin : Narrow g k)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {W : Nat} (top : W ≤ Usize.max)
    (l : Nat) : ∀ {F : Access.Flow} {n : Nat}, Grows g s paths c F n → n < Usize.max →
      left F.clock < l → ∀ {w : walk.Pending (graph.Node × exposure.Slot)} {m : Nat},
        SourceScheduledSettlement.Stack (Queued (Stored g) F) m w →
          m + (k + 2) * left F.clock ≤ W →
            exposure.collect.Flow.expression_loop w F g s f map i
              ⦃ t => After g s paths c F n t ⦄ := by
  induction l with
  | zero => exact fun _ _ bound => absurd bound (Nat.not_lt_zero _)
  | succ l ih =>
    intro F n v room bound w m stack space
    rw [exposure.collect.Flow.expression_loop.eq_def]
    go pop_runs stack as ⟨o,z⟩ ⟨rest,hit⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl v.still
    | some x =>
      obtain ⟨node,reader⟩ := x
      obtain ⟨⟨low,inside⟩,_⟩ := hit _ rfl
      dsimp only at low inside ⊢
      simp only [uncurry_apply_pair]
      go v.spend_runs as ⟨b,u⟩ ⟨plain,paid⟩
      simp only [uncurry_apply_pair]
      cases b with
      | false => exact returns rfl plain
      | true =>
        obtain ⟨clear,less,j,fit,good⟩ := paid rfl
        simp only [↓reduceIte]
        go stored_runs low as e read
        have term := h.terms e (List.mem_of_getElem? read)
        have cost : (k + 2) * left u + (k + 2) ≤ (k + 2) * left F.clock := by
          have := Nat.mul_le_mul_left (k + 2) (Nat.succ_le_of_lt less)
          rwa [Nat.mul_succ] at this
        have again {T : Access.Flow} {y : walk.Pending (graph.Node × exposure.Slot)} {r : Nat}
            (a : After g s paths c {F with clock := u} r T) (le : r ≤ n)
            (next : SourceScheduledSettlement.Stack (Queued (Stored g) T) (m+(k+2)) y) :
            exposure.collect.Flow.expression_loop y T g s f map i
              ⦃ t => After g s paths c F n t ⦄ := by
          have fewer : left T.clock ≤ left u := a.spent
          have scaled := Nat.mul_le_mul_left (k + 2) fewer
          obtain ⟨t,run,last⟩ := finishes (ih (a.flow.weaken le) room (by omega) next (by omega))
          exact returns run (good.then (a.then last))
        have kept {T : Access.Flow} {r : Nat} (a : After g s paths c {F with clock := u} r T) :
            SourceScheduledSettlement.Stack (Queued (Stored g) T) (m+(k+2)) z :=
          (carried rest a.size).weaken (Nat.le_add_right m (k+2))
        have down (term : Host.Storage.TermAddress g g.bodies.val.length e.term) :
            (do
              let (T,y) ← exposure.collect.Flow.descend {F with clock := u} g i reader e.term z
              exposure.collect.Flow.expression_loop y T g s f map i)
              ⦃ t => After g s paths c F n t ⦄ := by
          go h.descend_runs thin good.flow (by omega) site inside term (Q := Stored g)
            (fun ys ordered x hit => (by
              obtain ⟨xs,eq,_,all⟩ := h.children_listed thin term
              cases Option.some.inj (ordered.symm.trans eq)
              exact all x hit)) (w := z) (m := m) rest
            (by omega) as ⟨t,y⟩ ⟨next,more⟩
          simp only [uncurry_apply_pair]
          exact again next (by omega) more
        cases eq : e.term
        case Read x =>
          dsimp only
          go h.selection_runs low as r ok
          have named (r : «structure».Resolution) (ok : Selected p r) :
              (do
                let T ← exposure.paths.Flow.opened_name {F with clock := u} g s i reader r
                exposure.collect.Flow.expression_loop z T g s f map i)
                ⦃ t => After g s paths c F n t ⦄ := by
            go h.name_runs good.flow (by omega) site inside ok as t next
            exact again next (by omega) (kept next)
          cases r
          case Direct x =>
            dsimp only
            go h.member_read good.flow (by omega) ok inside as t next
            exact again next (by omega) (kept next)
          all_goals exact named _ ok
        case Parameter x =>
          dsimp only [exposure.collect.Flow.parameter]
          go h.parameter_runs (h.ground.climb i site) good.flow (by omega) inside x as t next
          exact again next (by omega) (kept next)
        case Dot a y o r b =>
          obtain ⟨one,two,three⟩ := h.dot_low read eq
          dsimp only
          go h.at_runs low as q _
          refine via (fun _ => True) (by quick) fun d _ => ?_
          refine via (fun x : Access.Flow × walk.Pending (graph.Node × exposure.Slot) =>
            After g s paths c {F with clock := u} (j+2) x.1 ∧
              SourceScheduledSettlement.Stack (Queued (Stored g) x.1) (m+2) x.2) ?_ ?_
          · split
            · simp only [exposure.paths.Flow.path,uncurry_apply_pair]
              go h.trail_runs good.flow (by omega) site inside low .Value as t next
              exact returns rfl ⟨next,(carried rest next.size).weaken (by omega)⟩
            · go push_runs rest (by omega) (y := (a,reader)) ⟨one,inside⟩ as y next
              refine via (fun _ => True) (by unfold exposure.collect.reads_fallback; quick)
                fun d _ => ?_
              refine via (fun y : walk.Pending (graph.Node × exposure.Slot) =>
                SourceScheduledSettlement.Stack (Queued (Stored g) F) (m+2) y) ?_ fun y last => ?_
              · split
                · exact push_runs next (by omega) (y := (b,reader)) ⟨two,inside⟩
                · exact returns rfl (next.weaken (by omega))
              · exact returns rfl ⟨(good.flow.weaken (by omega)).still,last⟩
          · rintro ⟨t,y⟩ ⟨next,more⟩
            simp only [uncurry_apply_pair]
            cases r with
            | none => exact again next (by omega) (more.weaken (by omega))
            | some r =>
              obtain ⟨xs,row,long,all⟩ := h.toView.row_read thin (three r rfl)
              dsimp only
              go h.bundle_runs next.flow (by omega) site (inside.trans_le next.size) row all more
                long (by omega) as ⟨x,y⟩ ⟨last,full⟩
              simp only [uncurry_apply_pair]
              exact again (next.then last) (by omega) (full.weaken (by omega))
        all_goals
          rw [eq] at down
          exact down (eq ▸ term)

/-- One written expression is collected within the clock. -/
theorem Mapped.expression_runs (h : Mapped p g s f map) (thin : Narrow g k)
    (v : Grows g s paths c F n) (room : n < Usize.max) (space : (k + 2) * c + 1 ≤ Usize.max)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {j : exposure.Slot}
    (inside : j.val < F.sets.val.length) {x : graph.Node} (low : x.val < g.nodes.val.length) :
    exposure.collect.Flow.expression F g s f map (i,j) x ⦃ t => After g s paths c F n t ⦄ := by
  unfold exposure.collect.Flow.expression
  simp only [uncurry_apply_pair]
  go stack_new (Queued (Stored g) F) as w none
  go push_runs none (by omega) (y := (x,j)) ⟨low,inside⟩ as w one
  have := Nat.mul_le_mul_left (k + 2) v.cap
  exact h.expression_steps thin site space _ v room (Nat.lt_succ_self _) one (by omega)

end RustM4.Configured.SourceScheduledChecks
