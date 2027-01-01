import Proofs.M4.SourceSheetSignatureCostVotes

/-! Bound the root input list through the two ordering passes.
The only property has no marker. No declaration, including one whose
argument is a spread, sets the solver's marker flag. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open katlang_kernel.«structure» Access.Root
open SourceSheetAnswers
open Configured.SourceAnswering (summary_iff)

variable {o : Opening} {a : Settled o} {q : Swept o}
  {f x : Facts} {i : graph.Instance}

private theorem unmarked (o : Opening) (h : i ∈ o.s.scopes.order.val) {body}
    (read : graph.Graph.body o.l.program i = .ok body) :
    ∀ j ∈ body.properties.val, ∀ p, graph.Graph.property o.l.program j = .ok p → p.marker = none := by
  have get := (Admit.body_iff ..).mp read
  rw [o.order.1.order] at h
  rcases List.mem_cons.mp h with rfl|mem
  · cases Option.some.inj (get.symm.trans (way o).body)
    rw [(way o).members]
    cases hc : o.c with
    | none => simp
    | some d =>
      intro j hit p seen
      simp only [Option.map_some,Option.toList_some,List.mem_singleton] at hit
      subst j
      obtain ⟨_,cl⟩ := clause hc
      simp [graph.Graph.property,fetch,cl.member] at seen
      exact seen ▸ cl.mark
  cases hc : o.c with
  | none => simp [hc] at mem
  | some d =>
    simp [hc] at mem
    subst i
    obtain ⟨_,cl⟩ := clause hc
    cases Option.some.inj (get.symm.trans cl.body)
    simp [cl.proc.members]

private theorem members {it xs} (rest : Rest it xs)
    (all : ∀ j ∈ xs, ∀ p, graph.Graph.property o.l.program j = .ok p → p.marker = none)
    (run : order.Facts.order_inputs_loop0_loop0 it f o.l.program = .ok x) : f = x := by
  induction xs generalizing it with
  | nil =>
    rw [order.Facts.order_inputs_loop0_loop0,exhausted rest,bind_ok] at run
    exact Result.ok_injective run
  | cons j xs ih =>
    obtain ⟨_,go,tail⟩ := RustM2.more rest
    rw [order.Facts.order_inputs_loop0_loop0,go,bind_ok] at run
    obtain ⟨p,read,run⟩ := returned run
    simp [all j List.mem_cons_self p read] at run
    exact ih tail (fun i hit => all i (List.mem_cons_of_mem _ hit)) run

private theorem markers {it xs} (rest : Rest it xs) (all : xs ⊆ o.s.scopes.order.val)
    (run : order.Facts.order_inputs_loop0 it f o.l.program = .ok x) : x = f := by
  induction xs generalizing it with
  | nil =>
    rw [order.Facts.order_inputs_loop0,exhausted rest,bind_ok] at run
    exact (Result.ok_injective run).symm
  | cons j xs ih =>
    obtain ⟨_,go,tail⟩ := RustM2.more rest
    rw [order.Facts.order_inputs_loop0,go,bind_ok] at run
    obtain ⟨b,read,run⟩ := returned run
    obtain ⟨_,iter,run⟩ := returned run
    cases Result.ok_injective iter
    obtain ⟨w,scan,run⟩ := returned run
    have eq := members (o := o) (by simpa using rest_start (alloc.vec.Vec.deref b.properties))
      (unmarked o (all List.mem_cons_self) read) scan
    subst w
    exact ih tail (fun _ hit => all (List.mem_cons_of_mem _ hit)) run

private structure State (a : Settled o) (f : Facts) : Prop where
  plain : f.spreads = false
  ans : AnswersAt a f
  width : ∀ y, f.summaries.val[(0#usize : Usize).val]? = some y → y.inputs.val.length ≤ size o

private theorem State.write {z back} (h : State a f) (edit : Facts.edit f i = .ok (z,back))
    (v : Summary) (bound : i = 0#usize → v.inputs.val.length ≤ size o) : State a (back v) := by
  rw [(Lookup.Census.edited edit v).2]
  refine ⟨h.plain,⟨h.ans.direct,h.ans.formal⟩,fun y hit => ?_⟩
  simp only [RustM3.write_val,List.getElem?_set] at hit
  split at hit
  · next eq =>
    split at hit
    · cases hit; exact bound (UScalar.eq_of_val_eq eq)
    cases hit
  exact h.width y hit

private theorem State.lower {n r back v} (h : State a f) (at_ : Facts.at f n = .ok (r,back)) :
    State a (back {r with lowered := some v}) := by
  have keep : ∀ j t, Points f j t → Points (back {r with lowered := some v}) j t := by
    rintro j t ⟨_,read,kind⟩
    have calm := (Configured.SourceAnswering.Calm.refl f).write at_ {r with lowered := some v} rfl rfl
    obtain ⟨u,get,eq,_⟩ := calm.symm.ref read
    exact ⟨u,get,eq.trans kind⟩
  refine ⟨?_,⟨fun d z i e n r get form read => keep _ _ (h.ans.direct d z i e n r get form read),
    fun d z k read mem => keep _ _ (h.ans.formal d z k read mem)⟩,?_⟩
  · rw [(Configured.SourceAnswering.at_read at_).2]; exact h.plain
  rw [(Configured.SourceAnswering.at_read at_).2]; exact h.width

private theorem occurrences (g : graph.Graph) (s : scope.Scopes) (a : Settled o) :
    ∀ it f, State a f → Returns (State a) (order.Facts.order_loop it f g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it f, State a f → Returns (State a) (loop it f))
  · frame_admissible
  intro loop ih it x keep out run
  obtain ⟨⟨node,j⟩,_,run⟩ := returned run
  cases node with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x keep _ run
    | some v =>
      obtain ⟨⟨r,_⟩,at_,run⟩ := returned run
      exact ih j _ (keep.lower (v := v) at_) _ run

private theorem voted {z before} (prior : State a f) (read : Facts.summary f i = .ok z)
    (list : order.Facts.arranged before o.l.program q.s i false = .ok z.detected)
    (run : inputs.Facts.reorder_inputs f o.l.program q.s i = .ok x) : State a x := by
  rw [inputs.Facts.reorder_inputs,read,bind_ok] at run
  obtain ⟨v,vote,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,certain⟩,keep,run⟩ := returned run
  have eq : f = y := by
    split at keep
    · obtain ⟨_,_,keep⟩ := returned keep
      exact (Prod.mk.inj (Result.ok_injective keep)).1
    exact (Prod.mk.inj (Result.ok_injective keep)).1
  subst y
  obtain ⟨w,sorted,run⟩ := returned run
  obtain ⟨chosen,take,run⟩ := returned run
  obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  apply prior.write edit
  intro root
  subst i
  have moved : w = v ∨ inputs.Votes.reorder v = .ok w := by
    cases certain
    · exact .inl (Result.ok_injective sorted).symm
    exact .inr sorted
  have no := noInputs (q := q) prior.ans list vote moved take
  simp [no]

private theorem level (prior : State a f)
    (run : order.Facts.order f o.l.program q.s i = .ok x) : State a x := by
  unfold order.Facts.order at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨w,scan,run⟩ := returned run
  have keep := occurrences _ _ _ _ _ prior _ scan
  obtain ⟨v,list,run⟩ := returned run
  obtain ⟨⟨z,back⟩,edit,run⟩ := returned run
  let y := {z with detected := v}
  obtain ⟨hit,write⟩ := Lookup.Census.edited edit y
  have now : State a (back y) := keep.write edit y (fun h => keep.width z (by rwa [←h]))
  have get : Facts.summary (back y) i = .ok y := by
    apply summary_iff.mpr
    rw [write]
    exact (RustM3.write_val _ _ _ ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).1)
  obtain ⟨_,seen,run⟩ := returned run
  cases Result.ok_injective (seen.symm.trans get)
  split at run
  · exact voted (q := q) now get list run
  cases Result.ok_injective run
  exact now

private theorem bodies (q : Swept o) (a : Settled o) :
    ∀ it f, State a f → Returns (State a) (order.Facts.order_inputs_loop1 it f o.l.program
      q.s.levels q.s.order q.s.earlier q.s.start q.s.regions q.s.unused q.s.sites q.s.properties
      q.s.captures q.s.inferred q.s.excluded q.s.indexed q.s.module_reads) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct o.l.program q.s.levels q.s.order
    q.s.earlier q.s.start q.s.regions q.s.unused q.s.sites q.s.properties q.s.captures
    q.s.inferred q.s.excluded q.s.indexed q.s.module_reads
    (motive := fun loop => ∀ it f, State a f → Returns (State a) (loop it f))
  · frame_admissible
  intro loop ih it x keep out run
  obtain ⟨⟨node,j⟩,_,run⟩ := returned run
  cases node with
  | none => cases Result.ok_injective run; exact keep
  | some _ =>
    obtain ⟨_,step,run⟩ := returned run
    exact ih j _ (level (q := q) keep step) _ run

theorem inputs (a : Settled o) (room : Share o a.a 2) :
    a.f.spreads = false ∧ ∀ z, Facts.summary a.f 0#usize = .ok z →
      z.inputs.val.length ≤ size o := by
  obtain ⟨q,next⟩ := a.queue room.clear
  obtain ⟨x,proj,run⟩ := next (source_sheet_summaries q)
  have old := source_sheet_projection a q (source_sheet_summaries q) room x proj
  obtain ⟨plain,brief⟩ := Flag.projected q proj
  have start : State a {x with settled := true} := by
    refine ⟨plain,⟨old.direct,old.formal⟩,fun y hit => ?_⟩
    obtain ⟨l,get,_⟩ := o.order.1.root
    have low := (brief 0#usize y hit).1
    unfold Configured.SourceScheduledSettlement.span at low
    rw [get] at low
    exact low.trans ((Configured.SourceEntering.first_slight (l := o.l)
      o.start.look.owners).uses l (List.mem_of_getElem? get))
  rw [o.start.fields.table,order.Facts.order_inputs] at run
  obtain ⟨_,iter,run⟩ := returned run
  cases Result.ok_injective iter
  obtain ⟨v,scan,run⟩ := returned run
  have order : q.s.order.val = o.s.scopes.order.val := q.order.1.trans o.order.1.order.symm
  have rest : Rest ⟨alloc.vec.Vec.deref q.s.order,0⟩ o.s.scopes.order.val := by simp [Rest,order]
  have same := markers (o := o) rest (List.Subset.refl _) scan
  subst v
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,walk,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  have result := bodies q a _ _ start _ walk
  have last := (Prod.mk.inj (Result.ok_injective run)).1
  rw [←last]
  exact ⟨result.plain,fun y read => result.width y (summary_iff.mp read)⟩

end RustM4.Sheet.SourceSheetSignatureCost
