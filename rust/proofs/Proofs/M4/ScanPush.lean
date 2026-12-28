import Proofs.M4.ScanCells
import Proofs.M4.RootReturns

namespace RustM4.Loading.ScanProof

open Aeneas.Std katlang_kernel modules.discover RustM2 Access.Root

variable {g : graph.Graph} {root : graph.Instance} {keyName : graph.Name}

abbrev Keeps (g : graph.Graph) (root : graph.Instance) (keyName : graph.Name)
    (s : Scan) (result : Result Scan) :=
  Returns (fun y => Good g root keyName s → Good g root keyName y) result

theorem row_tasks {c : modules.discover.Context} {v : Slice graph.Node}
    (outside : c.branch = none → ∀ n ∈ v.val, Outside g root (.term n)) :
    ∀ x i, Keeps g root keyName x (Scan.rows_loop x c v i) := by
  apply Scan.rows_loop.fixpoint_induct c v
    (motive := fun loop => ∀ x i, Keeps g root keyName x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    rw [fetch,bind_ok] at run
    cases get : v.val[j.val]? with
    | none =>
      rw [get] at run
      exact ih x j y run ok
    | some n =>
      rw [get] at run
      obtain ⟨p,push,run⟩ := returned run
      exact ih _ j y run (ok.add (x := .Row n c) (fun clear => outside clear n (List.mem_of_getElem? get)) push)
  · cases Result.ok_injective run
    exact ok

theorem arm_tasks (c : modules.discover.Context) (arms : Vec graph.Arm) :
    ∀ x i, Keeps g root keyName x (Scan.clauses_loop x c arms i) := by
  apply Scan.clauses_loop.fixpoint_induct c arms
    (motive := fun loop => ∀ x i, Keeps g root keyName x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih x j y run ok
    | some arm =>
      obtain ⟨d,_,run⟩ := returned run
      obtain ⟨⟨a,b⟩,pick,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have marked : b ≠ none := by
        cases branch : d.branch <;> simp [branch,core.option.Option.is_none] at pick
        all_goals obtain ⟨_,rfl⟩ := pick; simp
      exact ih _ j y run (ok.add (x := .Body a.body {d with branch := b})
        (fun plain => (marked plain).elim) push)
  · cases Result.ok_injective run
    exact ok

theorem member_tasks {c : modules.discover.Context} {ps : Vec graph.Member}
    (outside : c.branch = none → ∀ (m : graph.Member) p, m ∈ ps.val →
      g.members.val[m.val]? = some p → Outside g root (.body p.body)) :
    ∀ x i, Keeps g root keyName x (Scan.properties_loop x g c ps i) := by
  apply Scan.properties_loop.fixpoint_induct g c ps
    (motive := fun loop => ∀ x i, Keeps g root keyName x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    rw [fetch,deref_val,bind_ok] at run
    cases get : ps.val[j.val]? with
    | none =>
      rw [get] at run
      exact ih x j y run ok
    | some m =>
      rw [get] at run
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨b,_,run⟩ := returned run
      obtain ⟨a,choice,run⟩ := returned run
      obtain ⟨u,read,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have same : c.branch = a.branch := by
        simp [modules.discover.Context.with,modules.discover.Context.below,lift] at lower
        subst d
        cases b <;> cases Result.ok_injective choice <;> rfl
      have valid : a.branch = none → Outside g root (.body u.body) := fun clear =>
        outside (same.trans clear) m u (List.mem_of_getElem? get) ((Admit.property_iff ..).mp read)
      exact ih _ j y run (ok.add (x := .Body u.body a) valid push)
  · cases Result.ok_injective run
    exact ok

end RustM4.Loading.ScanProof
