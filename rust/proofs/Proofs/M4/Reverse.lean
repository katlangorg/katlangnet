import Proofs.M4.Applied
import Proofs.M4.Consume
import Proofs.M4.Queue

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
    i a.meter xs j

theorem reverse {j : Usize} (le : j.val ≤ xs.val.length)
    (worked : visit a env s i xs j = .ok (z.log,z.program,z.map,z.meter))
    (ok : z.meter.failure = none) :
    Visits env s i a (xs.val.take j.val).reverse z := by
  generalize eq : j.val = k at *
  induction k generalizing j a with
  | zero =>
    have zero : ¬j > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [visit,rewrite.Rewrites.body_loop1,ite_eq_right zero] at worked
    cases a
    cases z
    cases Result.ok_injective worked
    exact .empty
  | succ k ih =>
    let m := core.num.Usize.saturating_sub j 1#usize
    have low : 0#usize < j := by simp [UScalar.lt_equiv,eq]
    have dec : m.val = k := by simp [m,RustM3.sub_val,eq]
    have lt : k < xs.val.length := by omega
    rw [visit,rewrite.Rewrites.body_loop1,ite_eq_left low] at worked
    cases budget : a.meter.failure with
    | some e =>
      simp [core.option.Option.is_none,budget] at worked
      have same : a.meter = z.meter := by simp_all
      rw [same,ok] at budget
      cases budget
    | none =>
      have read : xs.val[m.val]? = some xs.val[k] := by simp [dec,lt]
      unfold m at read
      simp only [core.option.Option.is_none,budget,lift,bind_ok,fetch,deref_val,read] at worked
      simp at worked
      obtain ⟨⟨r,g,v,b⟩,call,worked⟩ := returned worked
      have clear : b.failure = none := by
        cases h : b.failure with
        | none => rfl
        | some e =>
          simp [h] at worked
          rw [rewrite.Rewrites.body_loop1] at worked
          simp [core.option.Option.is_none,h] at worked
          have same : b = z.meter := by simp_all
          rw [same,ok] at h
          cases h
      simp [clear] at worked
      have rest := ih (a := ⟨g,v,b,r⟩) (j := m) worked dec lt.le
      rw [List.take_succ_eq_append_getElem lt,List.reverse_append]
      exact .next (b := ⟨g,v,b,r⟩) call rest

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
      obtain ⟨u,read,_⟩ := returned call
      simp only [signature.System.usage,fetch,bind_ok,deref_val] at read
      cases found : s.system.uses.val[n.val]? with
      | none => simp [found] at read
      | some v => exact ⟨v,rfl,complete⟩
    exact ih tail

end RustM4.Applied
