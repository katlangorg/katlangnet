import Proofs.M4.DeferredSites

/-! A discovered load can inherit a waiting clause from outside its
current body. Track the arm that supplied the handle through the
extracted scan, using the pinned Aeneas vector and slice models. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel modules.discover Access.Root

namespace SourceDiscoveryArms

open Loading.ScanProof (Maintains row_frame member_frame sibling nested)

private def Origin (g : graph.Graph) (branch : Option Waiting) : Prop :=
  ∀ w, branch = some w →
    ∃ a ∈ g.bodies.val, a.kind = .Family ∧ ∃ arm ∈ a.arms.val, arm.body = w.body

private def Enclosed (g : graph.Graph) : Task → Prop
  | .Body _ c | .Row _ c | .Children _ c _ => Origin g c.branch

private def Recorded (g : graph.Graph) (xs : alloc.vec.Vec Load) : Prop :=
  ∀ x ∈ xs.val, Origin g x.branch

private def Traced (g : graph.Graph) (s : Scan) : Prop :=
  Recorded g s.sites ∧ HoldsCells (Enclosed g) s.work

variable {g : graph.Graph} {s t : Scan} {c : modules.discover.Context}

private theorem enqueue {task work} (ok : Traced g s) (inside : Enclosed g task)
    (push : walk.Pending.push s.work task = .ok work) : Traced g {s with work := work} :=
  ⟨ok.1,ok.2.push inside push⟩

/-- Only the fresh annotation needs the current arm. On the other path
the old witness belongs to the enclosing context. -/
private theorem clauses {a : graph.Algorithm} (owner : a ∈ g.bodies.val)
    (family : a.kind = .Family) (outer : Origin g c.branch) :
    ∀ x i, Maintains (Traced g) x (Scan.clauses_loop x c a.arms i) := by
  apply Scan.clauses_loop.fixpoint_induct c a.arms
    (motive := fun loop => ∀ x i, Maintains (Traced g) x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    rw [fetch,RustM2.deref_val,bind_ok] at run
    cases read : a.arms.val[j.val]? with
    | none =>
      rw [read] at run
      exact ih x j y run ok
    | some arm =>
      rw [read] at run
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨⟨next,branch⟩,pick,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      have chosen : Origin g branch := by
        split at pick <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
        · intro w hit
          cases Option.some.inj hit
          exact ⟨a,owner,family,arm,List.mem_of_getElem? read,rfl⟩
        rwa [← sibling lower]
      exact ih _ j y run (enqueue (task := .Body next.body {d with branch := branch}) ok chosen push)
  cases Result.ok_injective run
  exact ok

private theorem rows {r : graph.Rows} (ok : Traced g s) (outer : Origin g c.branch)
    (run : Scan.rows s g r c = .ok t) : Traced g t := by
  unfold Scan.rows at run
  obtain ⟨_,_,run⟩ := returned run
  refine row_frame (P := Traced g) ?_ _ _ _ run ok
  intro n _ x w prior push
  exact enqueue (task := .Row n c) prior outer push

private theorem body {i : graph.Instance} (ok : Traced g s) (outer : Origin g c.branch)
    (run : Scan.body s g i c = .ok t) : Traced g t := by
  unfold Scan.body at run
  obtain ⟨a,get,run⟩ := returned run
  obtain ⟨family,decided,run⟩ := returned run
  obtain ⟨x,visit,run⟩ := returned run
  obtain ⟨d,lower,run⟩ := returned run
  have beforeOpens : Traced g x := by
    cases family
    · rw [ite_eq_right Bool.false_ne_true] at visit
      obtain ⟨u,below,visit⟩ := returned visit
      obtain ⟨_,outputs,properties⟩ := returned visit
      have same : c.branch = u.branch := by
        simp [modules.discover.Context.below,lift] at below
        subst u
        rfl
      have seen := rows ok (c := u) (by rwa [← same]) outputs
      rw [Scan.properties,get,bind_ok] at properties
      refine member_frame (P := Traced g) ?_ _ _ _ properties seen
      intro _ p _ _ ctx inherited y w prior push
      have known : Origin g ctx.branch := by rwa [← inherited]
      exact enqueue (task := .Body p.body ctx) prior known push
    rw [ite_eq_left rfl,Scan.clauses,get,bind_ok] at visit
    have owner := List.mem_of_getElem? ((Admit.body_iff ..).mp get)
    have kind : a.kind = .Family := by
      cases k : a.kind <;> simp [k] at decided ⊢
    exact clauses owner kind outer _ _ _ visit ok
  exact rows beforeOpens (c := d) (by rwa [← sibling lower]) run

set_option maxHeartbeats 1600000 in
private theorem row {n : graph.Node} (ok : Traced g s) (outer : Origin g c.branch)
    (run : Scan.row s g n c = .ok t) : Traced g t := by
  unfold Scan.row at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨args,_,run⟩ := returned run
  cases args with
  | none =>
    cases term : e.term <;> rw [term] at run
    case Block id =>
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      have known : Origin g d.branch := by rwa [← sibling lower]
      exact enqueue (task := .Body id d) ok known push
    all_goals
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact enqueue (task := .Children n c 0#usize) ok outer push
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨?_,ok.2⟩
    intro load mem
    change load ∈ v.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.1 load old
    exact outer

private theorem step {task : Task} (ok : Traced g s) (inside : Enclosed g task)
    (run : Scan.step s g task = .ok t) : Traced g t := by
  unfold Scan.step at run
  cases task with
  | Body => exact body ok inside run
  | Row => exact row ok inside run
  | Children n c i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨child,_,run⟩ := returned run
    cases child with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨m,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := enqueue (task := .Children n c j) ok inside push
      obtain ⟨fallback,_,run⟩ := returned run
      cases fallback
      · rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨d,sub,run⟩ := returned run
        obtain ⟨_,add,run⟩ := returned run
        cases Result.ok_injective run
        have childOrigin : Origin g d.branch := by rw [nested sub]; exact inside
        exact enqueue (s := {s with work := p}) (task := .Row m d) more childOrigin add
      rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact more

private theorem walkSites (g : graph.Graph) :
    ∀ x, Traced g x → Returns (Recorded g) (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Traced g x → Returns (Recorded g) (loop x))
  · frame_admissible
  intro loop ih x ok xs run
  dsimp only at run
  obtain ⟨⟨task,w⟩,pop,run⟩ := returned run
  cases task with
  | none => cases Result.ok_injective run; exact ok.1
  | some task =>
    obtain ⟨y,visit,run⟩ := returned run
    obtain ⟨inside,rest⟩ := ok.2.pop pop
    exact ih y (step (s := {x with work := w}) ⟨ok.1,rest⟩ inside visit) xs run

end SourceDiscoveryArms

open SourceDiscoveryArms

/-- An ordinary written function stores its own arm too. Only the arms
of a family can supply a waiting handle to a load. -/
theorem source_discovery_family {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, ∀ w, x.branch = some w →
      ∃ a ∈ g.bodies.val, a.kind = .Family ∧ ∃ arm ∈ a.arms.val, arm.body = w.body := by
  unfold sites at scan
  obtain ⟨p,empty,scan⟩ := returned scan
  obtain ⟨_,push,scan⟩ := returned scan
  refine walkSites g _ ?_ xs scan
  refine ⟨by simp [Recorded,alloc.vec.Vec.new],?_⟩
  have fresh : HoldsCells (Enclosed g) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  intro w hit
  cases hit

/-- Every waiting handle attached to a returned load came from an arm
stored in the graph passed to this scan, even under nested clauses. -/
theorem source_discovery_arms {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, ∀ w, x.branch = some w →
      ∃ a ∈ g.bodies.val, ∃ arm ∈ a.arms.val, arm.body = w.body := by
  intro x mem w tag
  obtain ⟨a,owner,_,arm⟩ := source_discovery_family scan x mem w tag
  exact ⟨a,owner,arm⟩

end RustM4.SourceAdmission
