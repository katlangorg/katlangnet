import Proofs.M4.SourceSheetAnswersReads
import Proofs.M4.SourceBranchProjection

/-! No root read contributes an input or waits for a decision. A negative vote
may still insert an exclusion, so keep that component of the scopes free. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Configured.SourceAnswering (next_rest level_iff summary_iff reference_iff)
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {o : Opening} {s u : scope.Scopes} {f t : Facts} {c z : Changes} {i : Usize}

private def Negative (v : inputs.Votes) :=
  v.order.val = [] ∧ ∀ x ∈ v.values.val, x.waiting = false

private theorem negative {v w : inputs.Votes} {g a} (prior : Negative v)
    (run : inputs.Votes.record v g s a (some false) = .ok w) : Negative w := by
  rw [inputs.Votes.record] at run
  obtain ⟨⟨_,x⟩,get,run⟩ := returned run
  simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
  cases Result.ok_injective run
  rw [inputs.Votes.id] at get
  obtain ⟨k,_,get⟩ := returned get
  cases k
  · obtain ⟨⟨_,_⟩,_,get⟩ := returned get
    obtain ⟨_,make,get⟩ := returned get
    cases Result.ok_injective make
    obtain ⟨_,push,get⟩ := returned get
    cases Result.ok_injective get
    refine ⟨prior.1,?_⟩
    simp [appended push]
    grind [Negative]
  cases Result.ok_injective get
  exact prior

private theorem inactive {m n : Usize} {g guard} (point : Points f n (.Direct m)) :
    inputs.participates f g i n guard = .ok (some false) := by
  obtain ⟨r,get,eq⟩ := point
  unfold inputs.participates
  rw [reference_iff.mpr get,bind_ok,eq]
  simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]

private def Resolved (g : graph.Graph) (f : Facts) (n : graph.Node) :=
  ∀ k, Reads g n k → ∃ m, Points f n (.Direct m)

private theorem voting (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance)
    (runtime : Option Bool) : ∀ it xs v, Rest it xs → (∀ n ∈ xs, Resolved g f n) →
      Negative v → Returns Negative (inputs.Facts.votes_loop it f g s i v runtime) := by
  apply inputs.Facts.votes_loop.fixpoint_induct f g s i runtime
    (motive := fun loop => ∀ it xs v, Rest it xs → (∀ n ∈ xs, Resolved g f n) →
      Negative v → Returns Negative (loop it v))
  · frame_admissible
  intro loop ih it xs v rest all prior w run
  dsimp only at run
  obtain ⟨⟨o,j⟩,next,run⟩ := returned run
  rcases next_rest rest next with ⟨rfl,rfl⟩|⟨n,ys,rfl,rfl,later⟩
  · cases Result.ok_injective run
    exact prior
  have tail : ∀ n ∈ ys, Resolved g f n := fun m hit => all m (List.mem_cons_of_mem _ hit)
  obtain ⟨e,get,run⟩ := returned run
  split at run
  all_goals first
    | exact ih j ys v later tail prior w run
    | rename_i k term
      obtain ⟨m,point⟩ := all _ List.mem_cons_self k ⟨e,(Admit.expr_iff ..).mp get,term⟩
      obtain ⟨place,_,run⟩ := returned run
      cases place with
      | none => exact ih j ys v later tail prior w run
      | some r =>
        dsimp only at run
        split at run
        · exact ih j ys v later tail prior w run
        obtain ⟨_,_,run⟩ := returned run
        rw [inactive point,bind_ok] at run
        cases runtime with
        | none =>
          simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,
            core.option.Option.is_none,Option.isNone_none] at run
          obtain ⟨_,step,run⟩ := returned run
          exact ih j ys _ later tail (negative prior step) w run
        | some b =>
          cases b <;>
            simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,
              core.option.Option.is_none,Option.isNone_some] at run
          all_goals
            obtain ⟨_,step,run⟩ := returned run
            exact ih j ys _ later tail (negative prior step) w run

private theorem unknown : ∀ it xs v, Rest it xs → (∀ x ∈ xs, x.waiting = false) →
    Returns (fun w => w = v) (inputs.Votes.unknown_loop it v) := by
  apply inputs.Votes.unknown_loop.fixpoint_induct
    (motive := fun loop => ∀ it xs v, Rest it xs → (∀ x ∈ xs, x.waiting = false) →
      Returns (fun w => w = v) (loop it v))
  · frame_admissible
  intro loop ih it xs v rest h w run
  dsimp only at run
  obtain ⟨⟨o,j⟩,next,run⟩ := returned run
  rcases next_rest rest next with ⟨rfl,rfl⟩|⟨n,ys,rfl,rfl,later⟩
  · cases Result.ok_injective run; rfl
  simp only [uncurry_apply_pair,h n List.mem_cons_self,Bool.false_eq_true,↓reduceIte] at run
  exact ih j ys v later (fun m hit => h m (List.mem_cons_of_mem _ hit)) w run

/-- Only reads in the root occurrence list can cast a root vote. -/
theorem decided {v unknowns chosen x}
    (same : Same o s) (projected : queries.Facts.project x o.s.program s 0#usize c = .ok (f,z))
    (vote : inputs.Facts.votes f o.s.program s 0#usize = .ok v)
    (miss : inputs.Votes.unknown v = .ok unknowns) (take : inputs.Votes.chosen v = .ok chosen) :
    unknowns = alloc.vec.Vec.new _ ∧ chosen = alloc.vec.Vec.new _ := by
  unfold inputs.Facts.votes at vote
  obtain ⟨start,init,vote⟩ := returned vote
  obtain ⟨runtime,_,vote⟩ := returned vote
  obtain ⟨l,get,vote⟩ := returned vote
  obtain ⟨_,begin_,vote⟩ := returned vote
  cases Result.ok_injective begin_
  have active := level_iff.mp get
  have known : ∀ n ∈ l.occurrences.val, Resolved o.s.program f n := by
    intro n mem k read
    rw [o.start.fields.table] at read
    have here : o.s.scopes.levels.val[(0#usize : Usize).val]? = some l := by
      have eq : s.levels = o.s.scopes.levels := by rw [same.shape]
      rwa [eq] at active
    obtain ⟨_,d,_,_,h,_⟩ := readAt here mem read
    refine ⟨d.member,project projected ?_ ?_⟩
    · exact fun _ _ _ => direct same h here mem read
    intro _ at_ no
    cases Option.some.inj (active.symm.trans at_)
    exact (no mem).elim
  have neg : Negative start := by
    unfold inputs.Votes.new at init
    obtain ⟨_,_,init⟩ := returned init
    cases Result.ok_injective init
    exact ⟨rfl,by simp⟩
  have rest : Rest ⟨alloc.vec.Vec.deref l.occurrences,0⟩ l.occurrences.val :=
    by simpa using rest_start (alloc.vec.Vec.deref l.occurrences)
  obtain ⟨nil,idle⟩ := voting _ _ _ _ _ _ _ _ rest known neg _ vote
  constructor
  · unfold inputs.Votes.unknown at miss
    obtain ⟨_,iter,miss⟩ := returned miss
    cases Result.ok_injective iter
    exact unknown _ _ _ (by simpa using rest_start (alloc.vec.Vec.deref v.values)) idle _ miss
  unfold inputs.Votes.chosen at take
  obtain ⟨_,iter,take⟩ := returned take
  cases Result.ok_injective iter
  rw [inputs.Votes.chosen_loop] at take
  obtain ⟨⟨a,b⟩,next,take⟩ := returned take
  have rest' : Rest ⟨alloc.vec.Vec.deref v.order,0⟩ [] :=
    by simpa [nil] using rest_start (alloc.vec.Vec.deref v.order)
  rcases next_rest rest' next with ⟨rfl,_⟩|⟨_,_,_,bad,_⟩
  · exact (Result.ok_injective take).symm
  cases bad

end RustM4.Sheet.SourceSheetAnswers
