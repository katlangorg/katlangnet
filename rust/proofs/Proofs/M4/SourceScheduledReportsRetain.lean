import Proofs.M4.SourceScheduledReportsNet
import Proofs.M4.SourceScheduledReportsProvision
import Proofs.M4.SourceScheduledReportsSave
import Proofs.M4.DeferredPermission
import Proofs.M4.SourceScheduleVolume
import Proofs.M4.SourceScheduleResolve
import Proofs.M4.SourceParserActions
import Proofs.M4.SourceReachedSettlementReads
import Proofs.M4.SourceScheduledSettlementEntry
import Proofs.M4.SourceComparisonRoom

/-! A document with waiting clauses saves its comparison history before the
passes change it. The scopes come from the settlement, which keeps every
place, and the program is the loaded one. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2 Structural
open SourceScheduledSettlement (returns finishes via Ground Written opened entry_ground)
open SourceScheduledChecks ParentGraph SourceImage SourceAdmission.SourceBranches
open Clauses (empty_access)
open Host.Storage (vertices InRange)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter}

private theorem acquired {t d profile ops policy inputs l}
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    admission.history.History.new = .ok l.deferred.history := by
  rw [katlang_kernel.acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,made,call⟩ := returned call
  cases Result.ok_injective call
  rw [materialization.Deferred.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,fresh,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact fresh

private theorem begun {old root} (run : katlang_kernel.begin l = .ok (a,old,root)) :
    a.prelude = l.prelude := by
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

private theorem headers {g : graph.Graph} : ∀ (n : Nat) (v : alloc.vec.Vec materialization.Original),
    g.bodies.val.length - v.val.length ≤ n →
      ∃ w, materialization.Deferred.retain_loop v g = .ok w := by
  intro n
  induction n with
  | zero =>
    intro v done
    rw [materialization.Deferred.retain_loop.eq_def]
    have same : v.length = v.val.length := rfl
    dsimp only
    rw [fetch,RustM2.deref_val,alloc.vec.Vec.len_val,List.getElem?_eq_none (by omega),bind_ok]
    exact ⟨v,rfl⟩
  | succ n ih =>
    intro v left
    rw [materialization.Deferred.retain_loop.eq_def]
    dsimp only
    rw [fetch,RustM2.deref_val,alloc.vec.Vec.len_val,bind_ok]
    cases read : g.bodies.val[v.length]? with
    | none => exact ⟨v,rfl⟩
    | some b =>
      have low := (List.getElem?_eq_some_iff.mp read).choose
      obtain ⟨w,push,grown⟩ := RustM2.push v ⟨b.kind,b.opens,b.output,b.parameters⟩
        (low.trans_le g.bodies.property)
      dsimp only
      rw [push,bind_ok]
      exact ih w (by rw [grown,List.length_append,List.length_singleton]; omega)

/-- The scopes after the settlement answer what the history asks. -/
theorem settled_read (state : Schedule.Settled l a s f k m) : Read l.program s := by
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ :=
    Schedule.initial_lookup Expansion.ParserJobs.source_parser_actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨ground,_⟩ := entry_ground Expansion.ParserJobs.source_parser_actions input start
    (SourceReachedSettlement.input_reads input)
  obtain ⟨same,_,_⟩ := opened start
  rw [same] at ground run
  have track := Settlement.tracks run
  obtain ⟨_,_,nodes,_⟩ :=
    Schedule.initial_counts Expansion.ParserJobs.source_parser_actions input
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := input
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  unfold HostRules.nodeUnits at nodes
  refine ⟨(homes first.owners).settled track,track.length.trans ground.levels,?_,?_,by omega,?_⟩
  · rw [track.order]
    exact ground.listed
  · intro v hit n mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
    have place : (s.levels.val.map Settlement.position)[i]? = some (Settlement.position v) := by
      rw [List.getElem?_map,read]
      rfl
    rw [track.levels,List.getElem?_map] at place
    obtain ⟨w,was,eq⟩ := Option.map_eq_some_iff.mp place
    have uses : w.occurrences = v.occurrences := by
      have := congrArg (fun x : scope.Level => x.occurrences) eq
      simpa [Settlement.position] using this
    exact ground.occurrences w (List.mem_of_getElem? was) n (uses ▸ mem)
  intro e hit fn r call
  rcases edges.termsAt e hit with place | ⟨_,read⟩
  · rw [call] at place
    cases place with
    | ordinary bound => exact bound.1
  rw [call] at read
  cases read

private theorem property_cost (xs : List graph.Member) :
    (xs.map (Written.Keys.entryCost empty_access)).sum = 7 * xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have word : Written.Keys.entryCost empty_access i = 7 := by
      have empty : empty_access.val = [] := rfl
      simp [Written.Keys.entryCost,empty,Written.Keys.metadata]
    simp only [List.map_cons,List.sum_cons,word,ih,List.length_cons]
    omega

private theorem charged {α : Type} {v : alloc.vec.Vec α} {xs : List (alloc.vec.Vec α)}
    (hit : v ∈ xs) : v.val.length ≤ (xs.map (fun x => x.val.length)).sum := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem hit
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

private theorem within {g : graph.Graph} (listed : PropertyOwners.Listed g)
    (once : PropertyOwners.Distinct g) (arms : Clauses.SourceFields.Short g)
    (nodes : HostRules.nodeUnits g ≤ 33554432) (links : HostRules.linkUnits g ≤ 134217728) :
    RustM4.Written.Keys.Room g empty_access := by
  unfold HostRules.nodeUnits at nodes
  unfold HostRules.linkUnits at links
  have max : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  constructor
  · intro b hit
    have := Clauses.SourceFields.declarations listed once b hit
    rw [property_cost]
    omega
  · intro b hit
    have := arms b hit
    omega
  · intro x hit
    have := charged hit
    omega
  intro x hit
  have := charged hit
  omega

/-- What a document with waiting clauses knows of its declarations. -/
theorem retained (state : Schedule.Settled l a s f k m) (used : s.regions.val ≠ []) (word : graph.Name) :
    ∃ h, admission.history.History.retain a.deferred.history a.program s word = .ok h ∧ Kept h 0 := by
  have reads := settled_read state
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  have input' := input
  obtain ⟨same,_,built⟩ := opened start
  obtain ⟨_,short,nodes,links⟩ :=
    Schedule.initial_counts Expansion.ParserJobs.source_parser_actions input
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  obtain ⟨t,cp,profile,ops,policy,inputs,d,i,fit,legal,read,root,load,image,edges,entered⟩ := input
  obtain ⟨owned,once⟩ := PropertyOwners.acquisition_positions load
  have enter : l.root = .some i := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,check,_,views⟩ := first_walk read image edges
  cases Result.ok_injective (check.symm.trans entered.2.2)
  obtain ⟨view,form,all,below,_⟩ := views i enter
  obtain ⟨left,right,_,stored⟩ := image.position read enter
  have here : .Body i ∈ view.nodes := by
    rw [all]
    exact (Host.Storage.within ..).mpr (List.getElem?_eq_some_iff.mp stored).choose
  rw [enter] at built
  have user : i ≠ l.prelude.owner := by rintro rfl; omega
  have fresh : i ≠ l.prelude.math := by rintro rfl; omega
  obtain ⟨⟨⟨rest,head,_⟩,_⟩,_⟩ := (root_build user fresh built).settled run
  obtain ⟨r,plan,top,below'⟩ := whole form owned.1 (SourceAdmission.Scan.published owned once) here
    (below.mp rfl)
  obtain ⟨o,walk,order,distinct,inside⟩ := plan.traversed top
  have few : o.after.val.length ≤ (parts l.program).length :=
    (distinct.subperm fun p hit =>
      (reached_parts form all owned.1 here (below' p (inside hit)).2).1).length_le
  have size := parts_size l.program
  have bounds := within owned once short nodes links
  unfold HostRules.nodeUnits at nodes
  have total : 3 * o.after.val.length + 0 ≤ 4294967295 := by omega
  have empty := acquired load
  obtain ⟨t₀,make,good,_⟩ := RustM4.Written.fresh
  have zero : t₀.classes.keys.val.length = 0 := by
    obtain ⟨index,get,_⟩ := Ownership.empty Usize
    simp only [admission.written.Shapes.new,catalog.Catalog.new,get,bind_ok] at make
    rw [← Result.ok_injective make]
    rfl
  rw [admission.history.History.new,make,bind_ok] at empty
  obtain ⟨_,_,empty⟩ := returned empty
  obtain ⟨_,_,empty⟩ := returned empty
  obtain ⟨_,_,empty⟩ := returned empty
  have first : l.deferred.history.exact = t₀ := by rw [← Result.ok_injective empty]
  have blank : alloc.vec.Vec.is_empty s.regions = .ok false := by
    simp [alloc.vec.Vec.is_empty,used]
  rw [Clauses.Permission.initial start,same]
  unfold admission.history.History.retain
  have top' : s.order.val[(0#usize : Usize).val]? = some i := by
    rw [head]
    rfl
  rw [blank,bind_ok,ite_eq_right (by simp),SourceScheduledTables.first_order,top',bind_ok]
  dsimp only
  obtain ⟨⟨e,u⟩,provide,eligible,unloaded⟩ := finishes (provisional_runs reads word)
  dsimp only at eligible unloaded
  rw [provide,bind_ok]
  obtain ⟨i₀,new,aligned,none,_⟩ := Ownership.empty Usize
  simp only [uncurry_apply_pair]
  rw [new,bind_ok,walk,bind_ok]
  obtain ⟨t₁,again,ready,classes,labels⟩ :=
    finishes (restart_runs (s := l.deferred.history.exact) (by rw [first]; exact good.listed))
  rw [again,bind_ok]
  obtain ⟨it,iter,rest⟩ := finishes (SourceScheduledSettlement.iter_runs o.after)
  rw [iter,bind_ok]
  have blank' : t₁.classes.keys.val.length = 0 := by
    rw [classes,first]
    exact zero
  obtain ⟨⟨z,w⟩,loop,one,two,three⟩ := finishes (saved_history (n := 0) plan bounds rest order inside
    ready ⟨by omega,by omega⟩ ⟨aligned,by simp [none]⟩ eligible.aligned)
  dsimp only at one two three
  rw [loop,bind_ok]
  exact ⟨_,rfl,one,by have := two.catalog; omega,three.1,unloaded.aligned⟩

/-- Retaining the history of a scheduled document returns. -/
theorem retention (state : Schedule.Settled l a s f k m) :
    ∃ d, materialization.Deferred.retain {a.deferred with layers := k} a.program s a.prelude =
      .ok d := by
  by_cases used : s.regions.val = []
  · obtain ⟨_,⟨_,start⟩,_⟩ := state
    obtain ⟨_,facts,_⟩ := opened start
    have blank : alloc.vec.Vec.is_empty s.regions = .ok true := by
      simp [alloc.vec.Vec.is_empty,used]
    unfold materialization.Deferred.retain «structure».solve.Layers.new
    rw [blank,bind_ok,ite_eq_left rfl,begun start,facts,bind_ok,bind_ok]
    exact ⟨_,rfl⟩
  have blank : alloc.vec.Vec.is_empty s.regions = .ok false := by
    simp [alloc.vec.Vec.is_empty,used]
  obtain ⟨h,keep,_⟩ := retained state used a.deferred.settings.directive
  obtain ⟨v,text⟩ := headers (g := a.program) _ a.deferred.text le_rfl
  unfold materialization.Deferred.retain
  rw [blank,bind_ok,ite_eq_right (by simp)]
  dsimp only
  rw [keep,bind_ok,text,bind_ok]
  exact ⟨_,rfl⟩

end RustM4.Configured.SourceScheduledReports
