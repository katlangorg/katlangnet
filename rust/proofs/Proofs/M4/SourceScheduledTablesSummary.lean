import Proofs.M4.SourceScheduledTablesChains
import Proofs.M4.SourceScheduledTablesReturns

/-! Build the summary of every stored body, scheduled or not. Only the
lone row of an inferred body is looked through, and such a row has been
inspected. The search for a selected inline body climbs to the root. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Ownership

/-- What the construction of the summary table reads. -/
structure Drawn (g : graph.Graph) (s : scope.Scopes) : Prop where
  levels : s.levels.val.length = g.bodies.val.length
  opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length
  outputs : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length
  rows : ∀ (i : Nat) l a, s.levels.val[i]? = some l → g.bodies.val[i]? = some a →
    a.kind = .Inferred → ∀ r ∈ l.written.val, Plain g r.value
  order : ∀ i ∈ s.order.val, i.val < g.bodies.val.length
  parents : ∃ h, Ranked s h
  select : ∀ (i : graph.Instance) n, i.val < g.bodies.val.length →
    Halts (scope.Scopes.select s i n .Lexical)

variable {g : graph.Graph} {s : scope.Scopes} {i : graph.Instance} {l : scope.Level}
  {a : graph.Algorithm}

private theorem referring (t : graph.Term) : Halts («structure».referring t) := by
  unfold «structure».referring
  repeat' halt_step

private theorem referenced {v : alloc.vec.Vec scope.Row} (rows : ∀ r ∈ v.val, Plain g r.value) :
    Halts (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope.Row)
        (alloc.vec.Vec.deref v) 0#usize
      match o with
      | none => .ok none
      | some row => do
        let written ← «structure».plain g row.value
        let e ← graph.Graph.expr g written
        let b ← «structure».referring e.term
        if b then .ok (some written) else .ok none) := by
  refine .after (fetch ..) ?_
  rw [deref_val]
  cases first : v.val[(0#usize : Usize).val]? with
  | none => exact .value none
  | some row =>
    obtain ⟨_,_,run,last⟩ := (rows row (List.mem_of_getElem? first)).returns
    refine .after run (.after ((Admit.expr_iff ..).mpr last) ?_)
    repeat' first | exact referring _ | halt_step

private theorem lone (q : Drawn g s) (low : i.val < g.bodies.val.length) :
    Halts («structure».lone_row g s i) := by
  have read := List.getElem?_eq_getElem low
  have here := List.getElem?_eq_getElem (q.levels ▸ low : i.val < s.levels.val.length)
  unfold «structure».lone_row
  refine .after ((Admit.body_iff ..).mpr read) (.after ((level_iff ..).mpr here) ?_)
  cases kind : (g.bodies.val[i.val]).kind
  case Inferred =>
    have rows := q.rows i.val _ _ here read kind
    refine .after rfl ?_
    repeat' first | exact referenced rows | halt_step
  all_goals exact .after rfl (.value none)

private theorem inferred_row (read : g.bodies.val[i.val]? = some a)
    (here : s.levels.val[i.val]? = some l) {row} (run : «structure».lone_row g s i = .ok row)
    (found : row.isSome = true) : a.kind = .Inferred := by
  unfold «structure».lone_row at run
  rw [(Admit.body_iff ..).mpr read,bind_ok,(level_iff ..).mpr here,bind_ok] at run
  cases kind : a.kind
  case Inferred => rfl
  all_goals
    rw [kind,bind_ok] at run
    cases Result.ok_injective run
    cases found

private theorem marked (here : s.levels.val[i.val]? = some l)
    (rows : ∀ r ∈ l.written.val, Plain g r.value) :
    Halts («structure».marked_name g s i) := by
  unfold «structure».marked_name
  refine .after ((level_iff ..).mpr here) ?_
  simp only [fetch,deref_val,bind_ok]
  cases first : l.written.val[(0#usize : Usize).val]? with
  | none => exact .value none
  | some row =>
    have plain := rows row (List.mem_of_getElem? first)
    obtain ⟨e,read⟩ := plain.stored
    obtain ⟨m,e',run,last⟩ := plain.returns
    refine .after ((Admit.expr_iff ..).mpr read) ?_
    cases e.term
    case Grace =>
      refine .after run (.after ((Admit.expr_iff ..).mpr last) ?_)
      cases e'.term <;> exact .value _
    all_goals exact .value _

private theorem climb {h} (ranked : Ranked s h) : ∀ c (i : graph.Instance), h i < c →
    i.val < s.levels.val.length → Halts («structure».selected_inline_loop s false (some i)) := by
  intro c
  induction c with
  | zero =>
    intro i low
    omega
  | succ c ih =>
    intro i rank low
    have here := List.getElem?_eq_getElem low
    have up : ∀ flag, Halts («structure».selected_inline_loop s flag (s.levels.val[i.val]).parent) := by
      intro flag
      cases flag with
      | true => exact ⟨true,by rw [«structure».selected_inline_loop.eq_def]; rfl⟩
      | false =>
        cases edge : (s.levels.val[i.val]).parent with
        | none => exact ⟨false,by rw [«structure».selected_inline_loop.eq_def]; rfl⟩
        | some k =>
          obtain ⟨inside,less⟩ := ranked.link i _ here k edge
          exact ih k (by omega) inside
    rw [«structure».selected_inline_loop.eq_def]
    refine .after ((level_iff ..).mpr here) ?_
    cases (s.levels.val[i.val]).ingress with
    | none => exact up false
    | some x => cases x <;> exact up _

private theorem selected (q : Drawn g s) (low : i.val < g.bodies.val.length) :
    Halts («structure».selected_inline s i) := by
  obtain ⟨h,ranked⟩ := q.parents
  have walk := climb ranked (h i + 1) i (Nat.lt_succ_self _) (q.levels ▸ low)
  unfold «structure».selected_inline
  refine .after (first_order s) ?_
  cases first : s.order.val[(0#usize : Usize).val]? with
  | none => exact .value false
  | some root =>
    have inside := q.order root (List.mem_of_getElem? first)
    refine .next (level_halts (q.levels ▸ inside)) (fun _ _ => ?_)
    repeat' halt_step

private theorem pending (q : Drawn g s) (low : i.val < g.bodies.val.length)
    (here : s.levels.val[i.val]? = some l) (rows : ∀ r ∈ l.written.val, Plain g r.value) :
    Halts («structure».pending_marker g s i) := by
  have word := marked here rows
  have inside := selected q low
  have level := level_halts (s := s) (i := i) (q.levels ▸ low)
  unfold «structure».pending_marker
  repeat' first | exact q.select _ _ low | halt_step

private theorem unbraced (q : Drawn g s) (low : i.val < g.bodies.val.length) :
    Halts («structure».unbraced g i) := by
  have read := List.getElem?_eq_getElem low
  have opens := rows_halt (q.opens _ (List.getElem_mem low))
  unfold «structure».unbraced
  refine .after ((Admit.body_iff ..).mpr read) ?_
  repeat' halt_step

/-- One summary returns for every stored body, including a pending one. -/
theorem summary (q : Drawn g s) (low : i.val < g.bodies.val.length) :
    Halts («structure».Summary.new g s i) := by
  have read := List.getElem?_eq_getElem low
  have here := List.getElem?_eq_getElem (q.levels ▸ low : i.val < s.levels.val.length)
  have body := (Admit.body_iff ..).mpr read
  have opens := rows_halt (q.opens _ (List.getElem_mem low))
  have output := only_halts (q.outputs _ (List.getElem_mem low))
  have plain := unbraced q low
  obtain ⟨row,run⟩ := lone q low
  have marker : core.option.Option.is_some row = true → Halts («structure».pending_marker g s i) := fun found =>
    pending q low here (q.rows i.val _ _ here read (inferred_row read here run found))
  unfold «structure».Summary.new
  refine .after run ?_
  dsimp only
  refine .next ?_ (fun _ _ => .after body ?_)
  · split
    · refine .after body ?_
      repeat' halt_step
    exact .value _
  repeat' first | exact marker ‹_› | halt_step

/-- The first table has one summary for each stored body. -/
theorem summaries (q : Drawn g s) (v : alloc.vec.Vec «structure».Summary)
    (small : v.val.length ≤ g.bodies.val.length) :
    ∃ ys, «structure».Facts.extend_loop0 v g s = .ok (ys,g.levels,g.next_identity,g.names,
      g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members) ∧
      ys.val.length = g.bodies.val.length := by
  obtain ⟨k,size⟩ := Nat.exists_eq_add_of_le small
  induction k generalizing v with
  | zero =>
    refine ⟨v,?_,size.symm⟩
    rw [«structure».Facts.extend_loop0]
    simp [size]
  | succ k ih =>
    obtain ⟨x,run⟩ := summary (i := alloc.vec.Vec.len v) q (by simp; omega)
    obtain ⟨w,push,add⟩ := RustM2.push v x (by have := g.bodies.property; omega)
    have len : w.val.length = v.val.length + 1 := by simp [add]
    obtain ⟨ys,rest,out⟩ := ih w (by omega) (by omega)
    refine ⟨ys,?_,out⟩
    have more : alloc.vec.Vec.len v < alloc.vec.Vec.len g.bodies := by
      change v.val.length < g.bodies.val.length
      omega
    rw [«structure».Facts.extend_loop0]
    simp only [ite_eq_left more,run,bind_ok,push]
    exact rest

end RustM4.Configured.SourceScheduledTables
