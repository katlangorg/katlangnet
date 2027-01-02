import Proofs.M4.SourceAnsweringFinish
import Proofs.M4.SourceAnsweringLanes
import Proofs.M4.SourceAnsweringRounds
import Proofs.M4.SourceAnsweringStart
import Proofs.M4.MemberSource
import Proofs.M4.SourceLoadedLookup
import Proofs.M4.SourceParserActions

/-! The settlement of a loaded program ends with saved answers that its final
facts give. Later stages change neither these facts nor the declarations. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root

variable {g h : graph.Graph} {s t : scope.Scopes} {f x : «structure».Facts} {W : World}
  {l k : «structure».solve.Layers} {m u : budget.Meter} {i : graph.Instance} {n : graph.Name}

private theorem Stage.fine (h : Stage g s W f) : Fine g s f := ⟨h.sound.ready,h.sound.stocked⟩

/-- The solver keeps the saved answers in order, also when a limit stops it. -/
private theorem solved (h : Stage g s W f) (seats : Seats s)
    (run : «structure».solve.run g s f l m = .ok (t,x,k,u)) : Fine g t x := by
  unfold «structure».solve.run at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨q,enqueue,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨s1,f1,_,_⟩,loop,run⟩ := returned run
      have next : Stage g s1 W f1 :=
        (rounds g _ s s f _ _ q ⟨h,seats,(desk_new seats enqueue).2.1⟩ (.refl h.inferred) _ loop).1
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨⟨_,_,_⟩,last,run⟩ := returned run
        cases Result.ok_injective run
        exact next.fine.finished last
      cases Result.ok_injective run
      exact next.fine
    cases Result.ok_injective run
    exact h.fine
  cases Result.ok_injective run
  exact h.fine

/-- The whole settlement keeps them in order. -/
private theorem settled_fine (seats : Seats s)
    (h : ∀ v, «structure».Facts.extend f g s = .ok v → Stage g s (world g s v) v)
    (run : «structure».settle g s f l m = .ok (t,x,k,u)) : Fine g t x := by
  unfold «structure».settle at run
  obtain ⟨v,extend,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,solve,run⟩ := returned run
  have done := solved (h v extend) seats solve
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_,_⟩,order,run⟩ := returned run
    have next := done.ordered order
    simp only [uncurry_apply_pair] at run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact next
    obtain ⟨_,flags,run⟩ := returned run
    cases Result.ok_injective run
    exact next.verdicts flags
  cases Result.ok_injective run
  exact done

/-- The scopes before the settlement have the same sites and the same occurrences. -/
private theorem first_rooted (rooted : Rooted g t) (kept : Settlement.Tracks t s) : Rooted g s := by
  refine ⟨fun i b y mem target path => ?_,fun i b y mem target path => ?_⟩
  · rw [← kept.sites]
    exact rooted.site i b y (by rwa [kept.order]) target path
  obtain ⟨z,now,hit⟩ := rooted.listed i b y (by rwa [kept.order]) target path
  have place : (t.levels.val.map Settlement.position)[i.val]? = some (Settlement.position z) := by
    rw [List.getElem?_map,now]
    rfl
  rw [kept.levels,List.getElem?_map] at place
  obtain ⟨q,old,eq⟩ := Option.map_eq_some_iff.mp place
  refine ⟨q,old,?_⟩
  have : q.occurrences = z.occurrences := by
    cases z
    cases q
    cases eq
    rfl
  rwa [this]

private theorem placed {k : Usize} (run : scope.Scopes.place s i = .ok (some k)) :
    i.val < s.levels.val.length := by
  unfold scope.Scopes.place at run
  obtain ⟨v,read,_⟩ := returned run
  exact (List.getElem?_eq_some_iff.mp (level_iff.mp read)).choose

private theorem shown_members (same : h.members = g.members) {o}
    (hit : Lookup.Shown g s f i n o) : Lookup.Shown h s f i n o := by
  cases hit with
  | absent miss => exact .absent miss
  | first hit member visible => exact .first hit (by rwa [same]) visible
  | later hit member hidden out => exact .later hit (by rwa [same]) hidden out

private theorem offers_members (same : h.members = g.members) {ps ms}
    (hit : Lookup.Offers g s f n ps ms) : Lookup.Offers h s f n ps ms := by
  induction hit with
  | none => exact .none
  | silent miss _ ih => exact .silent (shown_members same miss) ih
  | shown hit _ ih => exact .shown (shown_members same hit) ih

private theorem Fine.saved {a : Analysis} (fine : Fine g a.scopes a.facts)
    (members : a.program.members = g.members) : SavedAnswers a := by
  refine ⟨fun i v read k hit => ((fine.stocked.lists i v read).2 k).mp hit,fun n _ i r hit => ?_⟩
  obtain ⟨v,ms,closed,read,offers,final,eq⟩ :=
    (Sure.tier fine.ready.properties fine.ready.indexed fine.ready.offered fine.stocked
      (fine.stocked.sure i n r hit)).providers
  exact ⟨v,ms,closed,read,offers_members members offers,final,eq⟩

/-- Every saved answer of a loaded source is the one that its final facts give. -/
theorem source_provider_answers : SourceAdmission.SourceBranches.ProviderAnswers := by
  intro t cap profile ops policy inputs fit legal d l a read root run call image entered active
    initial
  have documents := SourceAdmission.SourceBranches.Expansion.ParserJobs.source_documents
  have edges := ((SourceAdmission.SourceBranches.Expansion.start documents.1 documents.2.1
    documents.2.2).addresses read fit legal root run).2
  obtain ⟨top,head⟩ := Option.ne_none_iff_exists'.mp root
  have input : Schedule.Input l :=
    ⟨_,_,_,_,_,_,_,top,fit,legal,read,head,run,image,edges,entered⟩
  obtain ⟨_,_,first,old,entry,staged,get,take,start,_,_,rewrites,facts,_,build,graph,_,ready⟩ :=
    Applied.receipt call legal
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨⟨_,_,_,trace,_⟩,rfl⟩ := ready (by rwa [← rewrites])
  obtain ⟨layers,budget,_,_,_,_,_,_,_,settle,_⟩ := trace.stages
  have evidence := initial _ build
  obtain ⟨_,_,_,members,properties,_⟩ :=
    ranked_submission call legal read run active build evidence.owners evidence.tables
  have kept := Settlement.tracks settle
  have rooted := first_rooted (settled_rooted ⟨input,⟨old,start⟩,settle⟩) kept
  have seats : Seats first.scopes := fun i k place => by
    refine SourceScheduledSettlement.opening_seats start i k ?_ place
    rw [graph,← (ordered_origins evidence.owners).1]
    exact placed place
  have slots : Lookup.Census.DistinctSlots l.program
      (Lookup.Census.owners l.prelude first.scopes) :=
    fun i _ => SourceImage.PropertyOwners.distinct_slots run i
  rw [graph] at rooted settle
  have fine := settled_fine seats (fun v extend =>
    ⟨first_sound evidence.owners evidence.tables.properties
      (fun i n m hit => (Lookup.indexed_slots evidence.owners hit).2.1) slots
      (starting_facts start) extend,evidence.tables.promotions,rooted⟩) settle
  rw [← facts] at fine
  exact Fine.saved (fine.scoped (properties.trans kept.properties.symm)) members

end RustM4.Configured.SourceAnswering
