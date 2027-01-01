import Proofs.M4.SourceSettlingMisses

/-! Only an open lookup adds an answer to a change record. Every other step of a
visit keeps the answers that the record already carries. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s : scope.Scopes} {f t : «structure».Facts} {c d : Changes}

theorem read_log {b} (run : Changes.read c = .ok (b,d)) : d.answers = c.answers := by
  rw [Lookup.charged] at run
  cases Result.ok_injective run
  rfl

theorem wait_log {i} (run : Changes.wait c i = .ok d) : d.answers = c.answers := by
  rw [Changes.wait] at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

private theorem observe_log {i v n} (run : Changes.observe c i v = .ok (n,d)) :
    d.answers = c.answers := by
  unfold Changes.observe at run
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,two,run⟩ := returned run
    cases Result.ok_injective run
    exact (wait_log two).trans (read_log one)
  cases Result.ok_injective run
  exact read_log one

private theorem gains (f : «structure».Facts) (s : scope.Scopes) (n : graph.Name)
    (chain : scope.Chain) (c : Changes) : ∀ o, Returns (fun p => p.2.answers = c.answers)
      (queries.may_gain_parameter_loop o f s n chain c) := by
  apply queries.may_gain_parameter_loop.fixpoint_induct f s n chain c
    (motive := fun loop => ∀ o, Returns (fun p => p.2.answers = c.answers) (loop o))
  · frame_admissible
  intro loop ih o p run
  dsimp only at run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih _ _ run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih _ _ run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih _ _ run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,wait,run⟩ := returned run
        cases Result.ok_injective run
        exact wait_log wait
      exact ih _ _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih _ _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih _ _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,wait,run⟩ := returned run
      cases Result.ok_injective run
      exact wait_log wait
    exact ih _ _ run

theorem gain_log {i n chain b} (run : queries.may_gain_parameter f s i n chain c = .ok (b,d)) :
    d.answers = c.answers := by
  unfold queries.may_gain_parameter at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact gains f s n chain _ _ (b,d) run

private theorem counts (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (n : graph.Name) (last : Usize) : ∀ c found i,
      Returns (fun p => p.2.answers = c.answers)
        (opens.Facts.count_loop f g s id n c last found i) := by
  apply opens.Facts.count_loop.fixpoint_induct f g s id n last
    (motive := fun loop => ∀ c found i,
      Returns (fun p => p.2.answers = c.answers) (loop c found i))
  · frame_admissible
  intro loop ih c found i p run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run; rfl
  obtain ⟨⟨go,_⟩,read,run⟩ := returned run
  cases go with
  | false => cases Result.ok_injective run; exact read_log read
  | true =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨_,_,run⟩ := returned run
      exact (ih _ _ _ _ run).trans (read_log read)
    | some _ =>
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none =>
        obtain ⟨_,_,run⟩ := returned run
        exact (ih _ _ _ _ run).trans (read_log read)
      | some _ =>
        obtain ⟨_,_,run⟩ := returned run
        split at run
        · cases Result.ok_injective run; exact read_log read
        obtain ⟨_,_,run⟩ := returned run
        exact (ih _ _ _ _ run).trans (read_log read)

theorem count_log {i n k} (run : opens.Facts.count f g s i n c = .ok (k,d)) :
    d.answers = c.answers := by
  rw [opens.Facts.count] at run
  obtain ⟨_,_,run⟩ := returned run
  exact counts f g s i n _ _ _ _ (k,d) run

private theorem binding_log {r n} (run : queries.receiver_of_binding g f r c = .ok (n,d)) :
    d.answers = c.answers := by
  unfold queries.receiver_of_binding at run
  cases r <;> dsimp only at run <;> first
    | (cases Result.ok_injective run; rfl)
    | (obtain ⟨_,_,run⟩ := returned run
       obtain ⟨_,_,run⟩ := returned run
       exact observe_log run)

private theorem navigated_log {r n} (run : queries.Facts.navigated f g r c = .ok (n,d)) :
    d.answers = c.answers := by
  unfold queries.Facts.navigated at run
  cases r <;> dsimp only at run <;> try (cases Result.ok_injective run; rfl)
  case Declared =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact observe_log run
  all_goals split at run <;> cases Result.ok_injective run <;> rfl

theorem expression_log {n} (run : queries.Facts.expression f g s n c = .ok (t,d)) :
    d.answers = c.answers := by
  rw [queries.Facts.expression] at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨_,x,_⟩,step,run⟩ := returned run
  have same : x.answers = c.answers := by
    cases term : e.term <;> simp only [term] at step <;>
      try (cases Result.ok_injective step; rfl)
    · obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,look,step⟩ := returned step
      cases Result.ok_injective step
      exact binding_log look
    · obtain ⟨_,_,step⟩ := returned step
      cases Result.ok_injective step
      rfl
    · rename_i receiver member selection args extra
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      by_cases selected : core.option.Option.is_some args = true
      · simp only [ite_eq_left selected] at step
        cases Result.ok_injective step
        rfl
      simp only [ite_eq_right selected] at step
      obtain ⟨⟨_,_⟩,look,step⟩ := returned step
      cases Result.ok_injective step
      exact navigated_log look
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact same

private theorem space_log {o r} (run : opens.Facts.open_namespace f o c = .ok (r,d)) :
    d.answers = c.answers := by
  unfold opens.Facts.open_namespace at run
  cases o <;> dsimp only at run <;> try (cases Result.ok_injective run; rfl)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨n,_⟩,look,run⟩ := returned run
  cases n <;> cases Result.ok_injective run <;> exact observe_log look

private theorem steps_log (g : graph.Graph) (s : scope.Scopes) : ∀ work f c a,
    Returns (fun p => p.2.2.answers = c.answers) (opens.Facts.target_loop work f g s c a) := by
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ work f c a,
      Returns (fun p => p.2.2.answers = c.answers) (loop work f c a))
  · frame_admissible
  intro loop ih work f c a p run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,space,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    exact (ih _ _ _ _ _ run).trans (space_log space)

private theorem target_log {n o} (run : opens.Facts.target f g s n c = .ok (o,t,d)) :
    d.answers = c.answers := by
  rw [opens.Facts.target] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,space,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  exact (steps_log g s _ _ _ _ (o,t,d) run).trans (space_log space)

private theorem scan_log (g : graph.Graph) (s : scope.Scopes) (owner : graph.Instance) :
    ∀ it f c ps seen closed, Returns (fun p => p.2.2.1.answers = c.answers)
      (opens.Facts.providers_loop it f g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it f c ps seen closed,
      Returns (fun p => p.2.2.1.answers = c.answers) (loop it f c ps seen closed))
  · frame_admissible
  intro loop ih it f c ps seen closed p run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some _ =>
    obtain ⟨⟨answer,_,_⟩,target,run⟩ := returned run
    have same := target_log target
    cases answer <;> try exact (ih _ _ _ _ _ _ _ run).trans same
    obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
    cases fresh
    · exact (ih _ _ _ _ _ _ _ run).trans same
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    exact (ih _ _ _ _ _ _ _ run).trans same

theorem providers_log {i} (run : opens.Facts.providers f g s i c = .ok (t,d)) :
    d.answers = c.answers := by
  unfold opens.Facts.providers at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,id,c',ps,closed⟩,looped,run⟩ := returned run
  have same := scan_log g s i _ f c _ _ _ (x,id,c',ps,closed) looped
  obtain ⟨e,pick,run⟩ := returned run
  have last : e.answers = c'.answers := by
    split at pick
    · cases Result.ok_injective pick; rfl
    obtain ⟨_,_,pick⟩ := returned pick
    dsimp only at pick
    split at pick <;> cases Result.ok_injective pick <;> rfl
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact last.trans same

private theorem captured_log {i n r} (run : opens.Facts.captured f s i n c = .ok (r,d)) :
    d.answers = c.answers := by
  rw [opens.Facts.captured] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨⟨_,_⟩,gain,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run <;> cases Result.ok_injective run <;> exact gain_log gain

private theorem named_log (i i1 i2 n n1 n2 n3 v v1 b i3 i4 i5 i6 i7 o b1)
    (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ steps c last target wait current stopped, Returns (fun p => p.1.answers = c.answers)
      (opens.Facts.direct_row_loop1 steps i i1 i2 n n1 n2 n3 v v1 b i3 i4 i5 i6 i7 o b1 g s id c
        last target wait current stopped) := by
  apply opens.Facts.direct_row_loop1.fixpoint_induct i i1 i2 n n1 n2 n3 v v1 b i3 i4 i5 i6 i7 o b1
    g s id (motive := fun loop => ∀ steps c last target wait current stopped,
      Returns (fun p => p.1.answers = c.answers)
        (loop steps c last target wait current stopped))
  · frame_admissible
  intro loop ih steps c last target wait current stopped p run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih _ _ _ _ _ _ _ _ run
    cases current <;> dsimp only at run <;> try exact ih _ _ _ _ _ _ _ _ run
    obtain ⟨m,_,run⟩ := returned run
    cases m with
    | none => exact ih _ _ _ _ _ _ _ _ run
    | some _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,look,run⟩ := returned run
      exact (ih _ _ _ _ _ _ _ _ run).trans (observe_log look)

private theorem block_log (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) :
    ∀ steps c last target wait current stopped, Returns (fun p => p.1.answers = c.answers)
      (opens.Facts.direct_row_loop3 steps f g s id c last target wait current stopped) := by
  apply opens.Facts.direct_row_loop3.fixpoint_induct f g s id
    (motive := fun loop => ∀ steps c last target wait current stopped,
      Returns (fun p => p.1.answers = c.answers)
        (loop steps c last target wait current stopped))
  · frame_admissible
  intro loop ih steps c last target wait current stopped p run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih _ _ _ _ _ _ _ _ run
    cases current <;> dsimp only at run <;> try exact ih _ _ _ _ _ _ _ _ run
    obtain ⟨m,_,run⟩ := returned run
    cases m with
    | none => exact ih _ _ _ _ _ _ _ _ run
    | some _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,look,run⟩ := returned run
      exact (ih _ _ _ _ _ _ _ _ run).trans (observe_log look)

private theorem row_log {i n r} (run : opens.Facts.direct_row f g s i n c = .ok (r,t,d)) :
    d.answers = c.answers := by
  rw [opens.Facts.direct_row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨e,_,run⟩ := returned run
  cases eq : e.term <;> simp only [eq] at run <;> try (cases Result.ok_injective run; rfl)
  · obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨⟨pending,_⟩,one,run⟩ := returned run
      cases pending
      case true => cases Result.ok_injective run; exact gain_log one
      obtain ⟨⟨_,_⟩,two,run⟩ := returned run
      cases Result.ok_injective run
      exact (captured_log two).trans (gain_log one)
    | some d =>
      cases d with
      | Parameter => cases Result.ok_injective run; rfl
      | Property =>
        dsimp only at run
        split at run
        · cases Result.ok_injective run; rfl
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,one,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,two,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        cases Result.ok_injective run
        exact (named_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ two).trans
          (observe_log one)
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,one,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,two,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases Result.ok_injective run
    exact (block_log _ _ _ _ _ _ _ _ _ _ _ _ two).trans (observe_log one)

theorem direct_log {i} (run : opens.Facts.direct_namespace f g s i c = .ok (t,d)) :
    d.answers = c.answers := by
  rw [opens.Facts.direct_namespace] at run
  obtain ⟨x,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; rfl
  cases eq : x.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; rfl
  case some =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,y,_⟩,get,run⟩ := returned run
    have current : y.answers = c.answers := by
      split at get
      · cases Result.ok_injective get; rfl
      split at get
      · cases Result.ok_injective get; rfl
      split at get
      · obtain ⟨_,_,get⟩ := returned get
        split at get
        · obtain ⟨⟨_,_,_⟩,look,get⟩ := returned get
          cases Result.ok_injective get
          exact row_log look
        cases Result.ok_injective get; rfl
      cases Result.ok_injective get; rfl
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact current
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases Result.ok_injective run
    exact current

private theorem extent_log {i n r} (run : queries.Facts.extent f g i n c = .ok (r,d)) :
    d.answers = c.answers := by
  rw [queries.Facts.extent] at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run <;> cases Result.ok_injective run <;> rfl
  | some stop =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; rfl
    split at run
    · obtain ⟨y,_,run⟩ := returned run
      cases kind : y.extent <;> simp only [kind] at run
      case Endless => cases Result.ok_injective run; rfl
      case Waiting =>
        obtain ⟨_,wait,run⟩ := returned run
        cases Result.ok_injective run
        exact wait_log wait
      case Ends =>
        cases step : stop.step <;> simp only [step] at run
        · cases Result.ok_injective run; rfl
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        split at run <;> cases Result.ok_injective run <;> rfl
    cases Result.ok_injective run; rfl

private theorem cycle_log {i n r}
    (run : queries.Facts.cycle_alternatives f g i n c = .ok (r,d)) : d.answers = c.answers := by
  unfold queries.Facts.cycle_alternatives at run
  obtain ⟨l,_,run⟩ := returned run
  cases l <;> dsimp only at run <;> try (cases Result.ok_injective run; rfl)
  obtain ⟨_,_,run⟩ := returned run
  split at run <;> try (cases Result.ok_injective run; rfl)
  obtain ⟨_,wait,run⟩ := returned run
  cases Result.ok_injective run
  exact wait_log wait

private theorem end_log {i n b r}
    (run : queries.Facts.destination f g i n b c = .ok (r,d)) : d.answers = c.answers := by
  unfold queries.Facts.destination at run
  obtain ⟨_,_,run⟩ := returned run
  repeat' split at run
  all_goals try first
    | (cases Result.ok_injective run; rfl)
    | exact cycle_log run
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,wait,run⟩ := returned run
      cases Result.ok_injective run
      exact wait_log wait
    all_goals cases Result.ok_injective run; rfl

private theorem shape_log {i r} (run : queries.Facts.structural f g i c = .ok (r,d)) :
    d.answers = c.answers := by
  unfold queries.Facts.structural at run
  obtain ⟨_,_,run⟩ := returned run
  have guarded : ∀ {y : Summary} {l : Link},
      (match y.guard with
        | .Waiting => .ok (Namespace.Pending,c)
        | .Allow =>
          match l with
          | .Pending => .ok (Namespace.Pending,c)
          | .Calculation => do
            let b ← queries.Facts.conditional_receiver f g i
            if b = true then .ok (Namespace.Runtime (some i),c) else .ok (Namespace.Known i,c)
          | .Runtime _ => .ok (Namespace.Runtime (some i),c)
          | .Target target => do
            let s1 ← f.summary target
            Changes.observe c target s1.surface
        | .Refuse => .ok (Namespace.Known i,c)) = Result.ok (r,d) → d.answers = c.answers := by
    intro y l run
    split at run
    · cases Result.ok_injective run; rfl
    · cases l <;> dsimp only at run <;> try (cases Result.ok_injective run; rfl)
      · obtain ⟨_,_,run⟩ := returned run
        split at run <;> cases Result.ok_injective run <;> rfl
      · obtain ⟨_,_,run⟩ := returned run
        exact observe_log run
    · cases Result.ok_injective run; rfl
  split at run
  · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · exact guarded run
    cases Result.ok_injective run; rfl
  exact guarded run

theorem transport_log {i b} (run : queries.Facts.transport f g i b c = .ok (t,d)) :
    d.answers = c.answers := by
  rw [queries.Facts.transport] at run
  obtain ⟨x,_,run⟩ := returned run
  cases eq : x.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; rfl
  case some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,c1⟩,extent,run⟩ := returned run
    have one : c1.answers = c.answers := by
      split at extent
      · obtain ⟨⟨_,_⟩,look,extent⟩ := returned extent
        obtain ⟨_,_,extent⟩ := returned extent
        split at extent
        · cases Result.ok_injective extent; exact extent_log look
        obtain ⟨⟨_,_⟩,_,extent⟩ := returned extent
        cases Result.ok_injective extent
        have same := extent_log look
        exact same
      cases Result.ok_injective extent; rfl
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,c2⟩,link,run⟩ := returned run
    have two : c2.answers = c.answers := by
      split at link
      · obtain ⟨_,_,link⟩ := returned link
        obtain ⟨_,_,link⟩ := returned link
        split at link
        · cases Result.ok_injective link; exact one
        obtain ⟨⟨_,_⟩,_,link⟩ := returned link
        cases Result.ok_injective link
        exact one
      cases Result.ok_injective link; exact one
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,c3⟩,last,run⟩ := returned run
    have three : c3.answers = c.answers := by
      split at last
      · obtain ⟨⟨_,_⟩,look,last⟩ := returned last
        obtain ⟨_,_,last⟩ := returned last
        split at last
        · cases Result.ok_injective last; exact (end_log look).trans two
        obtain ⟨_,_,last⟩ := returned last
        cases Result.ok_injective last
        have same := (end_log look).trans two
        exact same
      cases Result.ok_injective last; exact two
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,look,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact (shape_log look).trans three
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      have same := (shape_log look).trans three
      exact same
    cases Result.ok_injective run; exact three

end RustM4.Configured.SourceLocating
