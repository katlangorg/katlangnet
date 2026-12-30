import Proofs.M4.ImportSilent
import Proofs.M4.ImportLocations
import Proofs.M4.ImportWithout
import Proofs.M4.Unfetched

/-! Terminating source acquisition after a successful scan with no
eager request. This includes syntax errors and directives in clauses,
even when the deferred array starts with no entries and gains many. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

private theorem after_flags {g h : graph.Graph} {ps} (flags : Flags g ps h)
    (ready : Lowering.Prepared g 1) : Lowering.Prepared h 1 := by
  induction flags with
  | none => exact ready
  | next step _ ih => exact ih (marked ready step).1

private theorem finished {g h v u : graph.Graph} {t d ops p m}
    (stage : Initial t d ops g h p v) (result : Unfetched v m u)
    {table : modules.source.Inputs} {names : graph.Names} (prep : Lowering.Prepared {v with names} 1)
    (writes : Flags {v with names} m.deferred.val u) (profile : reader.Profile) :
    Done v (Lowering.baseOf 0#usize g) d profile p ops table m u := by
  refine ⟨⟨[],result.history _,?_,?_,?_,?_⟩,result.imports _ _,result.natives stage.catalogue,
    after_flags writes prep⟩
  · simp [result.sources]
  · simp [result.sources]
  · simp [Recorded,result.sources]
  · simp [Recorded,result.sources]

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ops : Slice prelude.Operation} {table : modules.source.Inputs} {root : graph.Instance}

theorem without_requests (read : parser.parse t cap profile = .ok d) (hit : d.root = some root)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (quiet : ∀ g h p v, Initial t d ops g h p v → SkipsFetch v p d)
    (scan : ∀ g h p v, Initial t d ops g h p v →
      ∀ a, graph.Graph.property v p.directive = .ok a →
        ∀ names, Words.Embeds v.names names → Words.Indexed names →
          ∃ xs : Sites, modules.discover.sites {v with names} a.name (start root) = .ok xs) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧
      l.modules.requests.val = [] ∧ l.modules.sources.val = [] ∧ l.modules.splices.val = [] := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,p,v,stage,extra⟩ :=
    initial_more (left := Resources.count table.resources.val)
      (ops := ops) first budget (Resources.sufficient (allocation_room read) data)
  have room := extra.room.space.words
  have skip := quiet _ _ _ _ stage
  suffices ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l by
    obtain ⟨l,run,_⟩ := this
    exact ⟨l,run,stage.skipped (by omega) skip run⟩
  apply finish stage policy
  intro a n found _
  let cfg := settings t d profile a.name
  obtain ⟨l,names,init,built⟩ := Resources.start (g := v) cfg table extra.room.indexed (by omega)
  have size := built.words
  have prep : Lowering.Prepared {v with names} 1 :=
    (extra.room.table built.targets.names built.names (by omega) (by omega) 0#usize).after
  obtain ⟨xs,seen⟩ := scan _ _ _ _ stage a found names built.names built.targets.names
  have key : l.directive = a.name := (loader_fields init).1
  rw [←key] at seen
  have why : cfg.blocked = true ∨ Loading.OnlyInClauses v root a.name := by
    rcases skip with bad | inside
    · exact .inl (by simp [cfg,settings,bad])
    exact .inr (inside root a hit ((Admit.property_iff ..).mp found))
  have silent : l.state.syntax_blocked = true ∨ Loading.Deferred xs.val := by
    rw [built.blocked]
    refine why.imp_right (fun clause => Loading.deferred_sites ?_ seen)
    rw [key]
    exact clause_names clause
  obtain ⟨cold,empty,_⟩ := Loading.initial init
  obtain ⟨w,placed,stack⟩ := Loading.schedule empty top seen (by simp)
  rw [List.append_nil] at stack
  obtain ⟨k,u,out,run⟩ := silent_run (l := {l with work := w})
    cold built.targets.table stack silent (Location.addresses seen)
    (by change l.state.deferred.val.length + _ ≤ _;simp [built.waiting]) n table
  have loaded : modules.acquire.load v (some root) p cfg (some table) n = .ok (k.state,u,out) := by
    unfold top start at placed
    simp only [modules.acquire.load,init,placed,run,bind_ok,uncurry_apply_pair]
  rw [hit]
  refine ⟨_,_,_,loaded,?_⟩
  have writable := NoLoads.writable (g := {v with names}) stage.reserved.rows seen
  obtain ⟨_,ps,log,flags,_⟩ := quiet_walk (l := {l with work := w}) cold built.cancelled
    stack silent writable run
  change k.state.deferred.val = l.state.deferred.val ++ ps at log
  rw [built.waiting,List.nil_append] at log
  have result := quiet_load stage.reserved.rows stage.ready.room.indexed (by omega)
    (run := loaded) (why.imp_right (fun q i eq => by cases eq;exact q))
  exact finished stage result prep (by rw [log];exact flags) profile

end RustM4.SourceImage.Imported
