import Proofs.M4.ClauseFrame
import Proofs.M4.RootReturns

/-! The selected address leaves the pending table on success. A refusal
still publishes the decision, even if the staged copy is withdrawn.
Neither path gives an admitted host a different source result. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 Access.Root modules.source

private theorem filter_pending {it : Iter PendingBody} {xs : List PendingBody}
    (tail : Rest it xs) (id : graph.Instance) (v : Vec PendingBody)
    (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, Modules.join_loop it id v = .ok w ∧
      w.val = v.val ++ xs.filter (fun x => x.body != id) := by
  induction xs generalizing it v with
  | nil =>
    rw [Modules.join_loop,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more tail
    simp only [List.length_cons] at room
    rw [Modules.join_loop,step,bind_ok]
    by_cases same : x.body = id
    · simpa [same] using ih next v (by omega)
    obtain ⟨v',pushed,equal⟩ := RustM2.push v x (by omega)
    obtain ⟨w,run,eq⟩ := ih next v' (by simp [equal]; omega)
    have diff : x.body.val ≠ id.val := mt UScalar.eq_of_val_eq same
    exact ⟨w,by simp [diff,pushed,run],by simp [eq,equal,diff]⟩

theorem joined (m : Modules) (id : graph.Instance) :
    ∃ result, Modules.join m id = .ok result ∧
      result = {m with deferred := result.deferred} ∧
      result.deferred.val = m.deferred.val.filter (fun x => x.body != id) ∧
      ∀ x ∈ result.deferred.val, x.body ≠ id := by
  have rest : Rest ⟨alloc.vec.Vec.deref m.deferred,0⟩ m.deferred.val := by simp [Rest]
  obtain ⟨w,run,eq⟩ := filter_pending rest id (alloc.vec.Vec.new _)
    (by simp)
  refine ⟨{m with deferred := w},?_,rfl,by simpa using eq,?_⟩
  · simp only [Modules.join,core.slice.Slice.iter,bind_ok,run]
  intro x mem
  change x ∈ w.val at mem
  simp [eq] at mem
  exact mt UScalar.val_eq_of_eq mem.2

private theorem refused_table (id : graph.Instance) (v : admission.Verdict) :
    ∀ (m : Modules) i, Returns (fun p => p.2.2.2.2.2.2.2.2.1 = m.published)
      (Modules.refuse_loop m id v i) := by
  apply Modules.refuse_loop.fixpoint_induct id v
    (motive := fun loop => ∀ (m : Modules) i,
      Returns (fun p => p.2.2.2.2.2.2.2.2.1 = m.published) (loop m i))
  · frame_admissible
  intro loop ih m i out run
  dsimp only at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have eq := ih _ _ _ run
    exact eq

private theorem published_refusal {m id v n} (run : Modules.refuse m id v = .ok n) :
    n.published = m.published := by
  rw [Modules.refuse] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,step,run⟩ := returned run
  cases Result.ok_injective run
  exact refused_table _ _ _ _ _ step

structure Decision (d : raw.Document) (id : graph.Instance) (a : Analysis) : Prop where
  clause : a.clause = some id
  document : a.document = d
  published : a.admission.isSome = true → a.modules.published = true
  admitted : a.admission = some .Admitted →
    RustM3.Projection.Eligible a ∧ ∀ x ∈ a.modules.deferred.val, x.body ≠ id

variable {a b : Analysis} {d : raw.Document} {id : graph.Instance}

theorem Origin.stopped (orig : Origin d id a) : Decision d id a :=
  ⟨orig.2.1,orig.1,by simp [orig.2.2],by simp [orig.2.2]⟩

theorem judged {r : materialization.Request} {copy}
    (orig : Origin d r.item.body a) (ready : RustM3.Projection.Eligible a)
    (visible : a.modules.published = true) (run : materialization.judge a r copy = .ok b) :
    Decision d r.item.body b := by
  rw [materialization.judge] at run
  split at run
  · cases Result.ok_injective run
    exact orig.stopped
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨v,_⟩,_,run⟩ := returned run
  obtain ⟨pass,verdict,run⟩ := returned run
  have yes : pass = true ↔ v = .Admitted := by
    cases v <;> cases Result.ok_injective verdict <;> simp
  cases pass with
  | false =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨m,failed,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨orig.2.1,orig.1,fun _ => (published_refusal failed).trans visible,?_⟩
    exact fun eq => (Bool.false_ne_true (yes.mpr (Option.some.inj eq))).elim
  | true =>
    obtain ⟨m,used,run⟩ := returned run
    obtain ⟨_,registered,run⟩ := returned run
    obtain ⟨_,rfl,_⟩ := Route.recorded registered
    cases Result.ok_injective run
    obtain ⟨fresh,built,shape,_,omits⟩ := joined a.modules r.item.body
    have unique := Result.ok_injective (built.symm.trans used)
    subst m
    have shown : fresh.published = true := by
      have eq := congrArg Modules.published shape
      exact eq.trans visible
    exact ⟨orig.2.1,orig.1,fun _ => shown,fun _ => ⟨ready,omits⟩⟩

private theorem renewed (orig : Decision d id a) (notAccepted : a.admission ≠ some .Admitted)
    (run : materialization.renew a = .ok b) :
    Decision d id b := by
  rw [materialization.renew] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨orig.clause,orig.document,orig.published,fun eq => (notAccepted eq).elim⟩

theorem withdrawn {attempt spreads body} (orig : Decision d id a)
    (notAccepted : a.admission ≠ some .Admitted)
    (run : materialization.withdraw a attempt spreads body = .ok b) : Decision d id b := by
  rw [materialization.withdraw] at run
  obtain ⟨m,forget,run⟩ := returned run
  obtain ⟨bit,_,run⟩ := returned run
  have visible : m.published = a.modules.published := by
    rw [Modules.forget] at forget
    obtain ⟨_,_,forget⟩ := returned forget
    obtain ⟨_,_,forget⟩ := returned forget
    cases Result.ok_injective forget
    rfl
  have kept : Decision d id {a with
      facts := {a.facts with spreads := spreads}
      modules := m
      exposure := {a.exposure with complete := false}} :=
    ⟨orig.clause,orig.document,fun h => visible.trans (orig.published h),
      fun eq => (notAccepted eq).elim⟩
  cases bit with
  | false => cases Result.ok_injective run; exact kept
  | true => exact renewed kept notAccepted run

end RustM4.Clauses
