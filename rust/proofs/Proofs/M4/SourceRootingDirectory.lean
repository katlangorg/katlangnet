import Proofs.M4.SourceRootingPlaces

/-! The directory of first captures. It enters each list once, and it pays for every entry before the
entry is made. Later lists and later work keep what it knows. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g h : graph.Graph} {ns : List Nat} {m u : budget.Meter} {d : signature.origins.Directory} {M N E : Nat}
  {l : graph.Patterns} {i : scope.Index signature.origins.Address} {v : alloc.vec.Vec signature.origins.Cycle}

/-- The table of first captures. Each entry is the place of a parameter with its name. -/
structure First (g : graph.Graph) (m : budget.Meter) (i : scope.Index signature.origins.Address) : Prop where
  table : Aligned i
  few : i.entries.val.length ≤ m.storage.val
  places : ∀ a n x, Entry i a n x → Placed g n x

/-- The directory has met each stored list at most once. -/
structure Surveyed (g : graph.Graph) (m : budget.Meter) (d : signature.origins.Directory) : Prop where
  listed : ∃ ws, Pool (· < g.patterns.val.length) d.indexed ws g.patterns.val.length
  first : First g m d.first

/-- The roots of every recorded cycle may stand in a stored list. -/
def Recorded (ns : List Nat) (v : alloc.vec.Vec signature.origins.Cycle) : Prop :=
  ∀ c ∈ v.val, ∀ r ∈ c.roots.val, Leafy ns r.parameter

/-- What sealing keeps between two groups: the directory, and the recorded cycles with stored roots.
While the meter is clean, each cycle has cost some work. The last one may be recorded at the limit. -/
structure Rooted (E : Nat) (ns : List Nat) (g : graph.Graph) (m : budget.Meter) (d : signature.origins.Directory)
    (v : alloc.vec.Vec signature.origins.Cycle) : Prop where
  survey : Surveyed g m d
  roots : Recorded ns v
  count : v.val.length + (m.max_work.val - m.work.val) ≤ E + 1
  clean : m.failure = none → v.val.length + (m.max_work.val - m.work.val) ≤ E

theorem First.later (e : First g m i) (a : Adds g h) (more : Later m u) : First h u i :=
  ⟨e.table,e.few.trans more.storage,fun x n y hit => (e.places x n y hit).adds a⟩

theorem Surveyed.later (e : Surveyed g m d) (a : Adds g h) (more : Later m u) : Surveyed h u d := by
  obtain ⟨ws,pool⟩ := e.listed
  have grown := a.count
  refine ⟨⟨ws ++ List.range' g.patterns.val.length (h.patterns.val.length - g.patterns.val.length),pool.table,fun x low => ?_,?_⟩,
    e.first.later a more⟩
  · by_cases old : x.val < g.patterns.val.length
    · exact (pool.left x old).imp id fun mem => List.mem_append_left _ mem
    · exact .inr (List.mem_append_right _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  · have := pool.room
    rw [List.length_append,List.length_range']
    omega

theorem Rooted.later (e : Rooted E ns g m d v) (a : Adds g h) (more : Later m u) : Rooted E ns h u d v := by
  have work := more.work
  refine ⟨e.survey.later a more,e.roots,?_,fun clear => ?_⟩
  · have := e.count
    rw [more.max_work]
    omega
  · have := e.clean (more.clean clear)
    rw [more.max_work]
    omega

private theorem visit_loop : ∀ (xs : List graph.Pattern) (z : walk.PatternWalk) (i : scope.Index signature.origins.Address)
    (m : budget.Meter), Patterns.Ready g z xs → First g m i →
      signature.origins.Directory.visit_loop g i l m z ⦃ j u => First g u j ∧ Later m u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro z i m ready e
    rw [signature.origins.Directory.visit_loop.eq_def]
    step with located_at ready as ⟨o,d,eq,_,_⟩
    cases o with
    | some x => simp at eq
    | none => exact returns rfl ⟨e,.refl m⟩
  | cons p xs ih =>
    intro z i m ready e
    rw [signature.origins.Directory.visit_loop.eq_def]
    step with located_at ready as ⟨o,d,eq,rest,stands⟩
    cases o with
    | none => simp at eq
    | some t =>
      obtain ⟨a,j,⟨kind,w,o⟩⟩ := t
      simp only [Option.map_some,List.head?_cons,Option.some.injEq] at eq
      subst eq
      have here := stands a j _ rfl
      cases kind
      case Bind b =>
        refine WP.spec_bind (SourceChoosing.allocate_runs m 1#usize) ?_
        rintro ⟨paid,m1⟩ ⟨later,yes,_⟩
        simp only [uncurry_apply_pair] at later yes ⊢
        have next := e.later (.refl g) later
        cases paid with
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          refine WP.spec_mono (ih d i m1 rest next) ?_
          rintro ⟨k,u⟩ ⟨a,b⟩
          exact ⟨a,later.trans b⟩
        | true =>
          simp only [ite_true]
          obtain ⟨_,grown,_⟩ := yes rfl
          have few := e.few
          have top := m1.storage.hmax
          have one : (1#usize).val = 1 := rfl
          obtain ⟨fresh,k,run,ok,_,change⟩ := Ownership.insert e.table l b.name ((a,j) : signature.origins.Address) (by scalar_tac)
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          have good : First g m1 k := by
            cases fresh with
            | false => exact (show k = i from change) ▸ next
            | true =>
              refine ⟨ok,by rw [change.1,List.length_append]; change _ + 1 ≤ _; omega,fun x n y hit => ?_⟩
              rcases (change.2 ..).mp hit with old | ⟨_,rfl,rfl⟩
              · exact e.places x n y old
              · exact ⟨_,b,here,rfl,rfl⟩
          refine WP.spec_mono (ih d k m1 rest good) ?_
          rintro ⟨k,u⟩ ⟨a,b⟩
          exact ⟨a,later.trans b⟩
      all_goals exact ih d i m rest e

/-- A list enters the directory once. -/
theorem visit_runs (shelf : Shelf g M N) (few : g.patterns.val.length < Usize.max) (e : Surveyed g m d)
    (low : l.val < g.patterns.val.length) :
    signature.origins.Directory.visit d g l m ⦃ i u => Surveyed g u i ∧ Later m u ⦄ := by
  obtain ⟨ws,pool⟩ := e.listed
  unfold signature.origins.Directory.visit
  refine WP.spec_bind (pool.insert few (x := l) low) ?_
  rintro ⟨fresh,j⟩ kept
  simp only [uncurry_apply_pair] at kept ⊢
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at kept ⊢
    exact returns rfl ⟨⟨⟨ws,kept⟩,e.first⟩,.refl m⟩
  | true =>
    simp only [ite_true] at kept ⊢
    obtain ⟨v,read⟩ : ∃ v, g.patterns.val[l.val]? = some v := ⟨_,List.getElem?_eq_getElem low⟩
    obtain ⟨xs,all,_⟩ := shelf.finite v (List.mem_of_getElem? read)
    obtain ⟨z,run,ready⟩ := Patterns.start read all
    rw [run,bind_ok]
    refine WP.spec_bind (visit_loop (l := l) xs z d.first m ready e.first) ?_
    rintro ⟨k,u⟩ ⟨good,later⟩
    simp only [uncurry_apply_pair] at good later ⊢
    exact returns rfl ⟨⟨⟨_,kept.2⟩,good⟩,later⟩

/-- A lookup gives the place of a parameter with this name. -/
theorem lookup_runs (e : Surveyed g m d) (l : graph.Patterns) (n : graph.Name) :
    signature.origins.Directory.lookup d l n ⦃ o => ∀ x, o = some x → Placed g n x ⦄ := by
  obtain ⟨o,run,found⟩ := indexed e.first.table l n
  unfold signature.origins.Directory.lookup
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl fun x no => nomatch no
  | some y => exact returns rfl fun x eq => e.first.places l n x ((found x).mp eq)

/-- **The directory of first captures.** A list enters it once, and every entry is paid for. A lookup gives the
place of a parameter with this name, and the parameter that is read there may stand in a stored list. -/
theorem source_directory_reads (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : g.patterns.val.length < Usize.max) (e : Surveyed g m d) (low : l.val < g.patterns.val.length) :
    signature.origins.Directory.visit d g l m ⦃ i u => Surveyed g u i ∧ Later m u ∧ ∀ ps n,
      signature.origins.Directory.lookup i ps n ⦃ o => ∀ x, o = some x → Placed g n x ∧
        katlang_kernel.signature.origins.Address.read x g ⦃ p => Leafy ns p ⦄ ⦄ ⦄ := by
  refine WP.spec_mono (visit_runs shelf few e low) ?_
  rintro ⟨i,u⟩ ⟨good,later⟩
  refine ⟨good,later,fun ps n => WP.spec_mono (lookup_runs good ps n) fun o found x eq => ?_⟩
  exact ⟨found x eq,address_runs names (found x eq)⟩

end RustM4.Configured.SourceRooting
