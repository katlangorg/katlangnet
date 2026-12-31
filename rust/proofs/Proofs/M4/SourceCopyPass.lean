import Proofs.M4.SourceCopyVisit
import Proofs.M4.ActiveNetwork

/-! The second comparison pass starts with the first scan's catalog.
Pending bodies have records but need no prior label. The remaining
dependencies must precede their users in the selected postorder. -/

namespace RustM4.Clauses.CopyKeys

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys Structural
  ParentGraph Admit.Walk SourceAdmission Completion

variable {g : graph.Graph} {r : Network} {xs : List Part}
  {acc : Slice host.Access} {s : admission.declarations.Tracker} {n : Nat}

def Inputs (g : graph.Graph) (r : Network) (p : Part) : Prop :=
  Children g true p (r.children p) ∧
  ∀ e ∈ r.children p, ∀ i, e.part = .Body i → ∃ b, g.bodies.val[i.val]? = some b

private theorem ready {p : Part} (input : Inputs g r p)
    (earlier : ∀ e ∈ (selected g r).children p, e.part ∈ xs)
    (covered : ∀ q ∈ xs, AvailablePart g s.exact q) :
    Ready g s.exact (r.children p) := by
  intro e he
  have known : available g e.part = true → AvailablePart g s.exact e.part :=
    fun live => covered _ (earlier e (List.mem_filter.mpr ⟨he,live⟩))
  cases h : e.part
  case Body i => exact input.2 e he i h
  all_goals rw [h] at known; exact known rfl

private theorem passPrefix {it} {rest : List Part}
    (order : Finishes (selected g r) xs) (valid : ∀ p ∈ xs, Inputs g r p)
    (tail : Rest it (xs ++ rest))
    (ok : Catalogued s.exact) (bounds : Room g acc)
    (room : Limit s.exact (2 * xs.length + n)) :
    ∃ j t, Rest j rest ∧
      admission.declarations.Tracker.add_loop0 it s g acc =
        admission.declarations.Tracker.add_loop0 j t g acc ∧
      Catalogued t.exact ∧ Limit t.exact n ∧
      ∀ p ∈ xs, AvailablePart g t.exact p := by
  induction order generalizing it rest n with
  | start => exact ⟨it,s,tail,rfl,ok,by simpa using room,by simp⟩
  | @next xs p _ earlier ih =>
    rw [List.append_assoc] at tail
    have cap : Limit s.exact (2 * xs.length + (2+n)) := by
      apply smaller room
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    obtain ⟨i,t,left,equation,catalog,space,covered⟩ :=
      ih (fun q hq => valid q (List.mem_append_left _ hq)) tail cap
    have input := valid p (by simp)
    obtain ⟨u,put,all,limit,keep,added⟩ :=
      visit input.1 catalog bounds space (ready input earlier covered)
    obtain ⟨j,get,more⟩ := RustM2.more left
    refine ⟨j,{t with exact := u},more,?_,all,limit,?_⟩
    · rw [equation,admission.declarations.Tracker.add_loop0,get,bind_ok]
      simp [put]
    intro q hq
    rcases List.mem_append.mp hq with mem|last
    · exact keep.part (covered q mem)
    cases List.mem_singleton.mp last
    exact added

theorem pass {xs : Vec Part}
    (order : Finishes (selected g r) xs.val) (valid : ∀ p ∈ xs.val, Inputs g r p)
    (ok : Catalogued s.exact) (bounds : Room g acc)
    (room : Limit s.exact (2 * xs.val.length)) :
    ∃ t, admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref xs,0⟩ s g acc = .ok t := by
  have tail := rest_start (alloc.vec.Vec.deref xs)
  rw [deref_val,← List.append_nil xs.val] at tail
  obtain ⟨j,t,left,equation,_⟩ :=
    passPrefix (n := 0) order valid tail ok bounds room
  exact ⟨t,by rw [equation,admission.declarations.Tracker.add_loop0,exhausted left,bind_ok]; rfl⟩

end RustM4.Clauses.CopyKeys
