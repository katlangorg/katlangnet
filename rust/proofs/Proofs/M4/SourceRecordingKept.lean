import Proofs.M4.SourceScheduledReportsRetain

/-! The history of a loaded document with room for a second walk. The first
walk may use any part of the address space that the second one leaves. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2 Structural
open SourceScheduledSettlement (returns finishes via opened)
open SourceScheduledChecks ParentGraph SourceImage SourceAdmission.SourceBranches
open SourceScheduledReports
open Clauses (empty_access)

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

/-- The first walk leaves room for `n` more classes. -/
private theorem retained (state : Schedule.Settled l a s f k m) (used : s.regions.val ≠ [])
    (word : graph.Name) {n : Nat} (free : 301989888 + n ≤ Usize.max) :
    ∃ h, admission.history.History.retain a.deferred.history a.program s word = .ok h ∧ Kept h n ∧
      Small h.variations 0 := by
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
  have total : 3 * o.after.val.length + n ≤ Usize.max := by omega
  have empty := acquired load
  obtain ⟨t₀,make,good,_⟩ := RustM4.Written.fresh
  have zero : t₀.classes.keys.val.length = 0 := by
    obtain ⟨index,get,_⟩ := Ownership.empty Usize
    simp only [admission.written.Shapes.new,catalog.Catalog.new,get,bind_ok] at make
    rw [← Result.ok_injective make]
    rfl
  rw [admission.history.History.new,make,bind_ok] at empty
  obtain ⟨_,_,empty⟩ := returned empty
  obtain ⟨names,other,empty⟩ := returned empty
  obtain ⟨_,_,empty⟩ := returned empty
  have first : l.deferred.history.exact = t₀ := by rw [← Result.ok_injective empty]
  have spare : Small l.deferred.history.variations 0 := by
    rw [← Result.ok_injective empty]
    obtain ⟨x,make,ok,size,_⟩ := Ownership.empty graph.Identity
    cases Result.ok_injective (make.symm.trans other)
    exact ⟨ok,by simp [size]⟩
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
  obtain ⟨⟨z,w⟩,loop,one,two,three⟩ := finishes (saved_history (n := n) plan bounds rest order inside
    ready ⟨by omega,by omega⟩ ⟨aligned,by simp [none]⟩ eligible.aligned)
  dsimp only at one two three
  rw [loop,bind_ok]
  exact ⟨_,rfl,⟨one,two.catalog,three.1,unloaded.aligned⟩,spare⟩

/-- What the retention leaves for a second walk that adds `n` classes. -/
theorem retained_room (state : Schedule.Settled l a s f k m) (used : s.regions.val ≠ []) {n : Nat}
    (free : 301989888 + n ≤ Usize.max) {d : materialization.Deferred}
    (keep : materialization.Deferred.retain {a.deferred with layers := k} a.program s a.prelude =
      .ok d) : Kept d.history n ∧ Small d.history.variations 0 := by
  have blank : alloc.vec.Vec.is_empty s.regions = .ok false := by
    simp [alloc.vec.Vec.is_empty,used]
  obtain ⟨h,run,ok⟩ := retained state used a.deferred.settings.directive free
  unfold materialization.Deferred.retain at keep
  simp only [blank,bind_ok,Bool.false_eq_true,↓reduceIte,run] at keep
  obtain ⟨_,_,keep⟩ := returned keep
  cases Result.ok_injective keep
  exact ok

end RustM4.Configured.SourceRecording
