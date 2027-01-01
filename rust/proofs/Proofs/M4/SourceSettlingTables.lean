import Proofs.M4.SourceSettlingOffers
import Proofs.M4.SolverKeys
import Proofs.M4.BlankOffers

/-! The tables that a clean settlement leaves. Every provider of a level has an
entry of its own in the table of open providers, so that table bounds all
providers together. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open SourceAdmission.SourceBranches
open SourceScheduledSettlement SourceReachedSettlement SourceScheduledResolution
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : Layers} {m : budget.Meter}

private theorem refused_record {m t : budget.Meter} {n : Usize}
    (run : budget.Meter.record m n = .ok (false,t)) : t.failure ≠ .none := by
  rw [budget.Meter.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,_,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  intro clean
  simp [clean] at flag

private theorem refused_storage {m t : budget.Meter} {n : Usize}
    (run : budget.Meter.allocate m n = .ok (false,t)) : t.failure ≠ .none := by
  rw [budget.Meter.allocate] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,_,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨flag,rfl⟩ := last
  intro clean
  simp [clean] at flag

private theorem saved_layers {l : Loaded} {m reason a old}
    (made : Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

/-- A clean solver leaves small tables of offers. -/
private theorem solver_slim (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v) (narrow : NarrowRoom)
    (run : solve.run a.program a.scopes v a.deferred.layers a.meter = .ok (s,f,k,m))
    (clean : m.failure = none) : Slim f ∧ f.prelude = l.prelude := by
  have actions := Expansion.ParserJobs.source_parser_actions
  have opens := open_targets l input a old start
  have parted := solver_parts actions input start opens extend
    (narrow l input a old start v extend) run clean
  obtain ⟨⟨r,n',left,same,_⟩,_,small,native,_⟩ := parted
  refine ⟨?_,native⟩
  have order : s.order = a.scopes.order := by rw [left.noted.same,same]
  have cells : ∀ i, span s i = span a.scopes i := fun i => by
    rw [left.noted.same,same]
    rfl
  obtain ⟨single,_,live⟩ := actions.documents
  have known := input
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := known
  obtain ⟨_,_,_,_,opened',again,_,lookup,_⟩ :=
    SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image
        active
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨n,q,fresh,queue,_,entries,waiting,rows,aligned,empty⟩ := source_scheduled_queue lookup
  rw [saved_layers (Idle.settings load).2 opened'] at run
  unfold solve.run at run
  simp only [fresh,bind_ok] at run
  obtain ⟨⟨entered,c⟩,record,run⟩ := returned run
  cases entered with
  | false => cases Result.ok_injective run; exact absurd clean (refused_record record)
  | true =>
  obtain ⟨x,wide,run⟩ := returned run
  obtain ⟨y,deep,run⟩ := returned run
  obtain ⟨_,sum,run⟩ := returned run
  cases Result.ok_injective sum
  obtain ⟨⟨paid,t⟩,store,run⟩ := returned run
  cases paid with
  | false => cases Result.ok_injective run; exact absurd clean (refused_storage store)
  | true =>
  obtain ⟨_,made,run⟩ := returned run
  cases Result.ok_injective (made.symm.trans queue)
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨s1,f1,k1,b1⟩,loop,run⟩ := returned run
  obtain ⟨_,_,_,_,same,keep⟩ := solver_loop actions input start opens extend fresh record wide
    deep store entries waiting rows aligned empty (narrow l input a old start v extend c _ t q
      record store queue)
  cases Result.ok_injective (same.symm.trans loop)
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse still =>
    cases Result.ok_injective run
    exact absurd (by simp [clean]) still
  rename_i still
  obtain ⟨w,ready⟩ := keep (by simpa using still)
  have state := ready.steady
  obtain ⟨⟨_,_,_⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  exact finish_slim call clean left.ground state.formation state.limit state.stored
    (fun i hit => by rw [cells]; exact small i (by rwa [← order]))
    (fun i hit => by rw [cells]; exact opens i (by rwa [← order]))

/-- The offers and the built-in definitions after a clean settlement. -/
theorem settled_slim (narrow : NarrowRoom) (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : Slim f ∧ f.prelude = l.prelude := by
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  unfold «structure».settle at call
  obtain ⟨v,extend,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  change (if core.option.Option.is_none b.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs f1 a.program s1
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,k1,b)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh a.program next
      .ok (z,fresh,k1,b))
    else .ok (s1,f1,k1,b)) = Result.ok (s,f,k,m) at call
  split at call
  case isFalse failed =>
    cases Result.ok_injective call
    exact absurd (by simp [clean]) failed
  rename_i quiet
  obtain ⟨slim,native⟩ := solver_slim input start extend narrow run (by simpa using quiet)
  obtain ⟨⟨t,u⟩,order,call⟩ := returned call
  obtain ⟨same,native',_⟩ := ordered_offers order
  have last : Slim t ∧ t.prelude = l.prelude := by
    unfold Slim at slim ⊢
    rw [same,native']
    exact ⟨slim,native⟩
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true => cases Result.ok_injective call; exact last
  | false =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact last

/-- Distinct pairs of a level and a provider have entries of their own. -/
private theorem listed_supply (listed : Lookup.Census.Listed f)
    (table : Aligned f.offers.provided) :
    ((List.range f.summaries.val.length).map (SourceScheduledChecks.supply f)).sum ≤
      f.offers.provided.entries.val.length := by
  let keys : Nat → List (List Nat) := fun i => match f.summaries.val[i]? with
    | some y => y.providers.val.map fun p => [i,p.key.val]
    | none => []
  let all := f.offers.provided.keys.keys.val.map fun k => k.symbols.val.map UScalar.val
  have here : ∀ i x, f.summaries.val[i]? = some x →
      (x.providers.val.map Provider.key).Nodup ∧
        ∀ p ∈ x.providers.val, [i,p.key.val] ∈ all := by
    intro i x read
    have low := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨n,rfl⟩ : ∃ n : graph.Instance, n.val = i :=
      Lowering.address (low.trans_le f.summaries.property)
    obtain ⟨once,known⟩ := listed n x read
    refine ⟨once,fun p hit => ?_⟩
    obtain ⟨_,key,stored,symbols,_⟩ := known _ (List.mem_map_of_mem hit)
    exact List.mem_map.mpr ⟨key,List.mem_of_getElem? stored,by simp [symbols]⟩
  have sizes : (List.range f.summaries.val.length).map (SourceScheduledChecks.supply f) =
      (List.range f.summaries.val.length).map fun i => (keys i).length := by
    apply List.map_congr_left
    intro i _
    unfold SourceScheduledChecks.supply
    simp only [keys]
    cases f.summaries.val[i]? with
    | none => rfl
    | some y => exact (List.length_map _).symm
  have once : ((List.range f.summaries.val.length).flatMap keys).Nodup := by
    rw [List.nodup_flatMap]
    constructor
    · intro i _
      simp only [keys]
      split
      · next x read =>
        have := (here i x read).1
        rw [List.nodup_map_iff_inj_on (List.Nodup.of_map _ this)]
        intro p one q two same
        exact List.inj_on_of_nodup_map this one two
          (UScalar.eq_of_val_eq (List.cons.inj (List.cons.inj same).2).1)
      · exact List.nodup_nil
    · refine List.nodup_range.pairwise_of_forall_ne ?_
      intro i _ j _ differ key one two
      simp only [keys] at one two
      split at one <;> split at two <;> simp at one two
      obtain ⟨_,_,rfl⟩ := one
      obtain ⟨_,_,same⟩ := two
      exact differ (List.cons.inj same).1.symm
  have inside : (List.range f.summaries.val.length).flatMap keys ⊆ all := by
    intro key hit
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp hit
    simp only [keys] at hit
    split at hit
    · next x read =>
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hit
      exact (here i x read).2 p mem
    · cases hit
  have count := (List.subperm_of_subset once inside).length_le
  rw [List.length_flatMap] at count
  rw [sizes]
  refine count.trans ?_
  simp only [all,List.length_map]
  exact table.size.le

/-- All levels together have fewer providers than one table can hold. -/
theorem settled_supplied (narrow : NarrowRoom) (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : SourceScheduledChecks.Supplied f := by
  have small := (settled_slim narrow state clean).1.2
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  have empty := (opened start).2.1
  obtain ⟨v,grow,kept⟩ := Lookup.Census.tracked empty call
  have blank := Lookup.Census.initial_offers empty grow
  have first : Lookup.Census.Listed v := by
    intro i x read
    have none := blank.listed i x read
    simp [none]
  exact (listed_supply (kept.prior.listed first) kept.toKeys.provided).trans_lt small

/-- The whole solver keeps the misses of the first extension. -/
private theorem solved_misses {g : graph.Graph} {z s : scope.Scopes} {x v f : «structure».Facts}
    {m b : budget.Meter} {k} (extend : Facts.extend x g z = .ok v) (first : Traced g v)
    (run : solve.run g z v ⟨x,x⟩ m = .ok (s,f,k,b)) : Traced g f := by
  unfold solve.run at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨entered,_⟩,_,run⟩ := returned run
  cases entered with
  | false => cases Result.ok_injective run; exact first
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
  cases paid with
  | false => cases Result.ok_injective run; exact first
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨_,_,_,_⟩,loop,run⟩ := returned run
  have calm := looped g _ _ _ _ _ _ ⟨first,first,first⟩ _ loop
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_,_,_⟩,done,run⟩ := returned run
    cases Result.ok_injective run
    exact finished calm.here done
  cases Result.ok_injective run
  exact calm.here

/-- Every miss of a settled program names a body. -/
theorem settled_misses (state : Schedule.Settled l a s f k m) :
    ∀ x ∈ f.summaries.val, Within a.program x.direct_miss := by
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  unfold «structure».settle at call
  obtain ⟨v,extend,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  have held := (opening_state actions input start (input_reads input) extend).held
  have first : Traced a.program v := ⟨held.summaries,fun x hit => by
    rw [missless (opened start).2.1 extend x hit]
    trivial⟩
  have layers : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
    obtain ⟨single,_,live⟩ := actions.documents
    obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := input
    obtain ⟨_,_,_,_,opened',again,_⟩ :=
      SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image
          active
    cases Result.ok_injective (again.symm.trans start)
    exact saved_layers (Idle.settings load).2 opened'
  rw [layers] at run
  have here := solved_misses extend first run
  change (if core.option.Option.is_none b.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs f1 a.program s1
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,k1,b)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh a.program next
      .ok (z,fresh,k1,b))
    else .ok (s1,f1,k1,b)) = Result.ok (s,f,k,m) at call
  split at call
  case isFalse => cases Result.ok_injective call; exact here.2
  obtain ⟨⟨t,u⟩,order,call⟩ := returned call
  have last := (ordered_offers order).2.2 here
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true => cases Result.ok_injective call; exact last.2
  | false =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact last.2

end RustM4.Configured.SourceSettling
