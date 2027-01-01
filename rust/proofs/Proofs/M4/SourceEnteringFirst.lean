import Proofs.M4.SourceEnteringWalk
import Proofs.M4.SourceAcquiredGraph
import Proofs.M4.SourceRecoveredSpace
import Proofs.M4.SourceParserActions
import Proofs.M4.RootSource
import Proofs.M4.SourceRestartCapacity

/-! The first load starts in the invariant of the second one. So its end says what a
later selection finds: the files that the cache can offer, the owner of each waiting
clause, and how much room the lists of the loader still have. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

variable {l : Loader} {g : graph.Graph} {n : reports.Reports} {o : Origin}
  {units : List graph.Unit} {tasks : List Step}

private theorem one_stack {α : Type} {s : walk.Pending α} {xs ys : List α} (p : Stack s xs)
    (q : Stack s ys) : xs = ys := by
  induction xs generalizing s ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_,pop,_⟩ := q.pop
      cases Result.ok_injective (p.nil.symm.trans pop)
  | cons x xs ih =>
    obtain ⟨_,pop,rest⟩ := p.pop
    cases ys with
    | nil => cases Result.ok_injective (q.nil.symm.trans pop)
    | cons y ys =>
      obtain ⟨_,again,more⟩ := q.pop
      cases Result.ok_injective (pop.symm.trans again)
      rw [ih rest more]

private theorem departed (one : OneDocument) (first : Departure 380 o l g n tasks) :
    ∃ body, Running o.table body 3187750000 l g tasks := by
  have path := Journey.beginAt first
  have walking := Walking.initial one.root root_regions first
  have access := GraphAccess.initial first
  have stored := Stored.of (Registered.initial first)
  have slots := path.slots slot_price append_charge
  cases first with
  | @start t cap e h root a n prior names xs fit legal read clean stage region hit found init make
      built scan linked w stack =>
    have separate := one.root _ _ _ _ read clean
    have inside := (root_regions _ _ _ _ _ fit _ read separate _ _ _ _ stage _ hit _ built.names).2
    have blank : ∀ u s, ¬Recorded ({prior with work := w} : Loader).state u s := by
      rintro u s ⟨_,entry⟩
      change prior.state.sources.val[_]? = _ at entry
      simp [built.sources] at entry
    refine ⟨root,walking.loaded.targets,walking.registry,walking.loaded.state.aligned,
      ⟨fun u s entry => (blank u s entry).elim,?_,?_,?_⟩,walking.loaded.journal.imports,
      fun u s _ entry => (blank u s entry).elim,walking.loaded.booked,walking.loaded.state.reserve,
      stored,access,slots,walking.spelling,?_,inside,?_,?_,built.amount,built.size⟩
    · intro e mem
      change e ∈ prior.state.splices.val at mem
      simp [built.splices] at mem
    · intro e mem
      change e ∈ prior.state.splices.val at mem
      simp [built.splices] at mem
    · change prior.state.sources.val.length ≤ _
      simp [built.sources]
    · intro y mem
      obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      exact ⟨.inl rfl,scanned_reads access.edges access.safe walking.spelling scan x at_⟩
    · intro q mem
      change q ∈ prior.state.deferred.val at mem
      simp [built.waiting] at mem
    have valid := Unloaded.without_resources fit
    let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
    obtain ⟨links,within⟩ := source_links stage read valid policy
    have count := sufficient links (within _ hit) (separate _ hit _ _ stage.first stage.appended)
    obtain ⟨ys,again,width⟩ := initial_scan stage read valid policy count built.names prior.directive
    cases Result.ok_injective (again.symm.trans scan)
    have size := Absent.lowered_size stage read
    have price := region_rate _ _ _ _ read clean
    have short : t.val.length ≤ 2097152 := by
      by_contra long
      obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap o.profile (by omega)
      cases Result.ok_injective (read.symm.trans again)
      omega
    have low : t.val.length ≤ ceiling o.table := by
      apply le_min _ (by omega)
      exact Nat.le_of_not_gt fun over => legal ⟨o.table,rfl,short,over⟩
    have most : ceiling o.table ≤ 8388608 := Nat.min_le_right _ _
    have calls : requests o.table ≤ 256 := Nat.min_le_right _ _
    change (prior.state.deferred.val.length + prior.state.splices.val.length +
      ((Loading.visits top xs.val).length + spare 380 prior) : Nat) ≤ 3187750000
    rw [Imported.balance built rfl,built.waiting,built.splices]
    simp only [Loading.visits,List.length_map,List.length_nil]
    unfold allowance
    omega

/-- The invariant holds at each step of the first load. -/
theorem first_running (one : OneDocument) (path : Journey 380 o l g n units tasks) :
    ∃ body, Running o.table body 3187750000 l g tasks := by
  induction path with
  | beginAt first => exact departed one first
  | @advance l g n units x todo w k h out ids tasks path before live pop stack head call _ _ work ih =>
    obtain ⟨body,p⟩ := ih
    obtain ⟨_,_,_,_,again,next,after,_⟩ := entering_next one l g n x todo p live w pop stack
    cases Result.ok_injective (again.symm.trans call)
    cases one_stack after work
    exact ⟨body,next⟩

/-- What a load leaves of its files. -/
structure Stocked (table : modules.source.Inputs) (m : modules.source.Modules)
    (bodies words : Nat) : Prop where
  shelf : Shelf m
  roots : ∀ u s i, Recorded m u s → s.root = some i → i.val < bodies
  owners : ∀ q ∈ m.deferred.val, Known m q.owner
  requests : m.requests.val.length ≤ 256
  room : ∀ k : Loader, Limited table k → k.state.aggregate = m.aggregate →
    k.state.requests = m.requests →
      m.deferred.val.length + m.splices.val.length + spare 380 k ≤ 3187750000 ∧
      words + (spare 380 k + Resources.count table.resources.val) ≤ Usize.max

theorem first_stock {t cap profile ops policy table d} {l : Loaded}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy (some table) = .ok l) :
    Stocked table l.modules l.program.bodies.val.length
      l.program.names.words.val.length := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,i,b,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨old,_,_,_,same,path,_⟩ := atEnd
  obtain ⟨_,p⟩ := first_running single.single path
  have again : b.bodies.val.length ≤ l.program.bodies.val.length ∧
      l.program.names = b.names := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨v,push,slot⟩ := returned slot
    obtain ⟨_,eq⟩ := Prod.mk.inj (Result.ok_injective slot)
    rw [← eq]
    refine ⟨?_,rfl⟩
    change _ ≤ v.val.length
    rw [Host.pushedAny push,List.length_append]
    exact Nat.le_add_right _ _
  obtain ⟨more,names⟩ := again
  have left : b.names.words.val.length + (spare 380 old + Resources.count table.resources.val) ≤
      Usize.max := path.second_index.graph.space.words
  rw [← same]
  refine ⟨p.shelf,fun u s i entry root => (p.roots u s i entry root).trans_le more,p.owners,
    p.booked.requests,?_⟩
  intro k limits used asked
  have few := p.few
  have equal : spare 380 k = spare 380 old := by
    simp only [spare,Imported.remaining,limits.1,limits.2,p.limits.1,p.limits.2,used,asked]
  unfold due at few
  rw [equal,names]
  exact ⟨by omega,left⟩

end RustM4.Configured.SourceEntering
