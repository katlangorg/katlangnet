import Proofs.M4.Applied

/-! Each successful pass visits all recorded occurrences in reverse order.
The test for an empty work budget is inside the loop. Hence the final
absence of a limit suffices to rule out truncation at any earlier visit. -/

namespace RustM4.Applied

open Aeneas.Std katlang_kernel RustM2

variable {env : scope.Scopes} {s : signature.Selection} {i : graph.Instance}

inductive Visits (env : scope.Scopes) (s : signature.Selection) (i : graph.Instance) :
    State → List graph.Node → State → Prop where
  | empty {a} : Visits env s i a [] a
  | next {a n ns b z} :
      rewrite.Rewrites.occurrence a.log a.program a.map env s (i,n) a.meter =
        .ok (b.log,b.program,b.map,b.meter) →
      Visits env s i b ns z → Visits env s i a (n::ns) z

variable {a z : State} {xs : Vec graph.Node}

def visit (a : State) (env : scope.Scopes) (s : signature.Selection) (i : graph.Instance)
    (xs : Vec graph.Node) (j : Usize) :=
  rewrite.Rewrites.body_loop1 a.log a.program a.map env s.finished s.system.units s.system.equations s.system.earlier
    s.system.uses s.system.signatures s.system.conflicts s.system.order s.system.rows
    s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted
    i a.meter.work a.meter.reads a.meter.entries a.meter.storage a.meter.max_work a.meter.max_reads
    a.meter.max_entries a.meter.max_storage a.meter.failure a.meter.cancel_at xs j

/-- The regenerated loop passes the fields separately. This projection
keeps all ten fields, in particular both the failure and the cancellation
point. -/
def finished (a : State) :=
  (a.log,a.program,a.map,a.meter.work,a.meter.reads,a.meter.entries,a.meter.storage,
    a.meter.max_work,a.meter.max_reads,a.meter.max_entries,a.meter.max_storage,
    a.meter.failure,a.meter.cancel_at)

private theorem state_eq (eq : finished a = finished z) : a = z := by
  rcases a with ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_⟩,_⟩
  rcases z with ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_⟩,_⟩
  simp only [finished,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

/-- An empty or already stopped invocation returns before another
occurrence, even with a nonempty order. -/
theorem visit_stopped {j : Usize} (stopped : a.meter.failure ≠ none) :
    visit a env s i xs j = .ok (finished a) := by
  rw [visit,rewrite.Rewrites.body_loop1.eq_def]
  split
  · obtain ⟨e,he⟩ := Option.ne_none_iff_exists'.mp stopped
    simp [core.option.Option.is_none,he,finished]
  rfl

/-- Record the exact prefix of calls. On a stop at an occurrence
the saved index is the length of the unvisited suffix. -/
inductive Prefix (env : scope.Scopes) (s : signature.Selection) (i : graph.Instance) :
    State → List graph.Node → State → Prop where
  | empty {a : State} : Prefix env s i a [] a
  | stopped {a : State} {ns : List graph.Node} : a.meter.failure ≠ none → Prefix env s i a ns a
  | paid {a : State} {n : graph.Node} {ns : List graph.Node} {b z : State} :
      a.meter.failure = none →
      rewrite.Rewrites.occurrence a.log a.program a.map env s (i,n) a.meter =
        .ok (b.log,b.program,b.map,b.meter) →
      b.meter.failure = none →
      Prefix env s i b ns z → Prefix env s i a (n::ns) z
  | last {a : State} {n : graph.Node} {ns : List graph.Node} {b : State} {j : Usize} :
      a.meter.failure = none →
      rewrite.Rewrites.occurrence a.log a.program a.map env s (i,n) a.meter =
        .ok (b.log,b.program,b.map,b.meter) →
      b.meter.failure ≠ none → j.val = ns.length →
      Prefix env s i a (n::ns) {b with log := {b.log with stopped := some (i,some j)}}

theorem visited_prefix {j : Usize} (le : j.val ≤ xs.val.length)
    (worked : visit a env s i xs j = .ok (finished z)) :
    Prefix env s i a (xs.val.take j.val).reverse z := by
  generalize eq : j.val = k at *
  induction k generalizing j a with
  | zero =>
    have zero : ¬ j > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [visit,rewrite.Rewrites.body_loop1.eq_def,ite_eq_right zero] at worked
    cases state_eq (a := a) (z := z) (Result.ok_injective worked)
    exact .empty
  | succ k ih =>
    let m := core.num.Usize.saturating_sub j 1#usize
    have low : 0#usize < j := by simp [UScalar.lt_equiv,eq]
    have dec : m.val = k := by simp [m,RustM3.sub_val,eq]
    have lt : k < xs.val.length := by omega
    by_cases start : a.meter.failure = none
    · rw [visit,rewrite.Rewrites.body_loop1.eq_def,ite_eq_left low] at worked
      have read : xs.val[m.val]? = some xs.val[k] := by simp [dec,lt]
      unfold m at read
      simp only [core.option.Option.is_none,start,lift,bind_ok,fetch,deref_val,read] at worked
      simp at worked
      obtain ⟨⟨r,g,v,b⟩,call,worked⟩ := returned worked
      rw [← start] at call
      rw [List.take_succ_eq_append_getElem lt,List.reverse_append]
      cases h : b.failure with
      | none =>
        simp only [uncurry_apply_pair,show b.failure.isSome = false by simp [h],
          Bool.false_eq_true,↓reduceIte] at worked
        have rest := ih (a := ⟨g,v,b,r⟩) (j := m) worked dec lt.le
        exact .paid (b := ⟨g,v,b,r⟩) start call h rest
      | some e =>
        simp only [uncurry_apply_pair,show b.failure.isSome = true by simp [h],↓reduceIte] at worked
        let last : State := ⟨g,v,b,{r with stopped := some (i,some m)}⟩
        have off : last.meter.failure ≠ none := by simp [last,h]
        have stop := visit_stopped (env := env) (s := s) (i := i) (xs := xs) (j := m) off
        unfold visit at stop
        have same : last = z := state_eq (Result.ok_injective (stop.symm.trans worked))
        rw [← same]
        exact .last (b := ⟨g,v,b,r⟩) (j := m) start call off (by simp [dec,lt.le])
    rw [visit_stopped start] at worked
    cases state_eq (Result.ok_injective worked)
    exact .stopped start

theorem Prefix.complete {ns} (trail : Prefix env s i a ns z) (ok : z.meter.failure = none) :
    a.meter.failure = none ∧ Visits env s i a ns z := by
  induction trail with
  | empty => exact ⟨ok,.empty⟩
  | stopped off => exact (off ok).elim
  | paid start call _ _ ih => exact ⟨start,.next call (ih ok).2⟩
  | last _ _ off _ => exact (off ok).elim

theorem reverse {j : Usize} (le : j.val ≤ xs.val.length)
    (worked : visit a env s i xs j = .ok (finished z))
    (ok : z.meter.failure = none) :
    Visits env s i a (xs.val.take j.val).reverse z :=
  ((visited_prefix le worked).complete ok).2

theorem used {ns : List graph.Node} (walk : Visits env s i a ns z) {n : graph.Node} (atN : n ∈ ns) :
    ∃ (before after : State) (u : signature.Use), s.system.uses.val[n.val]? = some u ∧
      rewrite.Rewrites.occurrence before.log before.program before.map env s (i,n) before.meter =
        .ok (after.log,after.program,after.map,after.meter) := by
  induction walk with
  | empty => cases atN
  | @next a j rest b z call _ ih =>
    rcases List.mem_cons.mp atN with same | tail
    · subst j
      refine ⟨a,b,?_⟩
      have complete := call
      rw [rewrite.Rewrites.occurrence] at call
      simp only [rewrite.records,bind_ok,uncurry_apply_pair] at call
      obtain ⟨u,read,_⟩ := returned call
      simp only [signature.System.usage,fetch,bind_ok,deref_val] at read
      cases found : s.system.uses.val[n.val]? with
      | none => simp [found] at read
      | some v => exact ⟨v,rfl,complete⟩
    exact ih tail

end RustM4.Applied
