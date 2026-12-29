import Proofs.M4.ScanCells
import Proofs.M4.RootReturns

namespace RustM4.Loading.ScanProof

open Aeneas.Std katlang_kernel modules.discover RustM2 Access.Root

variable {g : graph.Graph} {root : graph.Instance} {keyName : graph.Name}

abbrev Keeps (g : graph.Graph) (root : graph.Instance) (keyName : graph.Name)
    (s : Scan) (result : Result Scan) :=
  Returns (fun y => Good g root keyName s → Good g root keyName y) result

/-- The scan builds the same work stack for reachability and for the
proof that a waiting body cannot be part of the prelude. -/
def Pushes (P : Scan → Prop) (x : Task) : Prop :=
  ∀ {s w}, P s → walk.Pending.push s.work x = .ok w → P {s with work := w}

abbrev Maintains (P : Scan → Prop) (s : Scan) (result : Result Scan) :=
  Returns (fun y => P s → P y) result

theorem row_frame {P : Scan → Prop} {c : modules.discover.Context} {v : Slice graph.Node}
    (add : ∀ n ∈ v.val, Pushes P (.Row n c)) :
    ∀ x i, Maintains P x (Scan.rows_loop x c v i) := by
  apply Scan.rows_loop.fixpoint_induct c v
    (motive := fun loop => ∀ x i, Maintains P x (loop x i))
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
      exact ih _ j y run (add n (List.mem_of_getElem? get) ok push)
  · cases Result.ok_injective run
    exact ok

theorem arm_frame {P : Scan → Prop} (c : modules.discover.Context) (arms : Vec graph.Arm)
    (add : ∀ i (d : modules.discover.Context),
      (∃ w, d.branch = some w ∧ (w.body = i ∨ c.branch = some w)) → Pushes P (.Body i d)) :
    ∀ x i, Maintains P x (Scan.clauses_loop x c arms i) := by
  apply Scan.clauses_loop.fixpoint_induct c arms
    (motive := fun loop => ∀ x i, Maintains P x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih x j y run ok
    | some arm =>
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨⟨a,b⟩,pick,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have parent : c.branch = d.branch := by
        simp [modules.discover.Context.with,modules.discover.Context.below,lift] at lower
        subst d
        rfl
      have choice : ∃ w, b = some w ∧ (w.body = a.body ∨ c.branch = some w) := by
        cases branch : d.branch <;> simp [branch,core.option.Option.is_none] at pick
        · obtain ⟨rfl,rfl⟩ := pick
          exact ⟨_,rfl,.inl rfl⟩
        · obtain ⟨rfl,rfl⟩ := pick
          exact ⟨_,rfl,.inr (parent.trans branch)⟩
      exact ih _ j y run (add a.body {d with branch := b} choice ok push)
  · cases Result.ok_injective run
    exact ok

theorem member_frame {P : Scan → Prop} {c : modules.discover.Context} {ps : Vec graph.Member}
    (add : ∀ (m : graph.Member) p, m ∈ ps.val → g.members.val[m.val]? = some p →
      ∀ d : modules.discover.Context, c.branch = d.branch → Pushes P (.Body p.body d)) :
    ∀ x i, Maintains P x (Scan.properties_loop x g c ps i) := by
  apply Scan.properties_loop.fixpoint_induct g c ps
    (motive := fun loop => ∀ x i, Maintains P x (loop x i))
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
      exact ih _ j y run (add m u (List.mem_of_getElem? get)
        ((Admit.property_iff ..).mp read) a same ok push)
  · cases Result.ok_injective run
    exact ok

theorem row_tasks {c : modules.discover.Context} {v : Slice graph.Node}
    (outside : c.branch = none → ∀ n ∈ v.val, Outside g root (.term n)) :
    ∀ x i, Keeps g root keyName x (Scan.rows_loop x c v i) := by
  apply row_frame
  intro n mem s w ok push
  exact ok.add (x := .Row n c) (fun clear => outside clear n mem) push

theorem arm_tasks (c : modules.discover.Context) (arms : Vec graph.Arm) :
    ∀ x i, Keeps g root keyName x (Scan.clauses_loop x c arms i) := by
  apply arm_frame
  rintro i d ⟨w,marked,_⟩ s u ok push
  exact ok.add (x := .Body i d) (fun plain => by simp [plain] at marked) push

theorem member_tasks {c : modules.discover.Context} {ps : Vec graph.Member}
    (outside : c.branch = none → ∀ (m : graph.Member) p, m ∈ ps.val →
      g.members.val[m.val]? = some p → Outside g root (.body p.body)) :
    ∀ x i, Keeps g root keyName x (Scan.properties_loop x g c ps i) := by
  apply member_frame
  intro m p mem read d same s w ok push
  exact ok.add (x := .Body p.body d) (fun clear => outside (same.trans clear) m p mem read) push

end RustM4.Loading.ScanProof
