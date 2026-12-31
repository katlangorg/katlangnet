import Proofs.M4.SourceReachedSettlement
import Proofs.M4.SourceScheduledResolutionRounds

/-! What the solver leaves to the passes after it, next to its sound tables:
the scopes of the opening up to the two tables of noted names, room for more
such names, and the built-in definitions of the program. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement SourceReachedSettlement
open katlang_kernel.«structure».solve (Queue)

/-- The state between the solver and the passes after it. The scopes `z` are
those of the opening. -/
structure Parted (g : graph.Graph) (z : scope.Scopes) (p : prelude.Prelude) (s : scope.Scopes)
    (f : «structure».Facts) : Prop where
  left : ∃ r n, Left g r n s f ∧ r = {z with inferred := r.inferred, excluded := r.excluded} ∧
    3*r.inferred.entries.val.length ≤ Usize.max
  all : SourceReachedSettlement.total z z.order.val ≤ 4194304
  small : ∀ i ∈ z.order.val, span z i ≤ 4194304
  native : f.prelude = p
  room : g.bodies.val.length < Usize.max

private theorem saved_layers {l : Loaded} {m reason a old}
    (made : «structure».solve.Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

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

/-- A clean result of the whole solver, with everything the next passes need. -/
theorem solver_parts (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    (narrow : ∀ m x t q,
      budget.Meter.record a.meter (alloc.vec.Vec.len a.scopes.order) = .ok (true,m) →
      budget.Meter.allocate m x = .ok (true,t) → Queue.new a.scopes = .ok q →
      Narrow a.program a.scopes v t q)
    {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers} {b : budget.Meter}
    (run : «structure».solve.run a.program a.scopes v a.deferred.layers a.meter = .ok (s,f,k,b))
    (clean : b.failure = .none) : Parted a.program a.scopes l.prelude s f := by
  obtain ⟨single,_,live⟩ := actions.documents
  have known := input
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := known
  obtain ⟨_,_,_,_,opened',again,_,lookup,_⟩ :=
    SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image active
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨n,q,fresh,queue,_,entries,waiting,rows,aligned,empty⟩ := source_scheduled_queue lookup
  rw [saved_layers (Idle.settings load).2 opened'] at run
  unfold «structure».solve.run at run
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
    deep store entries waiting rows aligned empty (narrow c _ t q record store queue)
  cases Result.ok_injective (same.symm.trans loop)
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse still =>
    cases Result.ok_injective run
    exact absurd (by simp [clean]) still
  rename_i still
  have quiet : b1.failure = none := by simpa using still
  obtain ⟨w,ready⟩ := keep quiet
  obtain ⟨good,_,storage,_⟩ := recorded record
  obtain ⟨limit,_,_⟩ := opened_meter start good
  obtain ⟨_,few⟩ := granted (by rw [storage]; exact limit) wide deep store
  have large : 4294967295 ≤ Usize.max := by scalar_tac
  have first := (opening_ready actions input start extend record wide deep store entries waiting
    rows aligned empty).steady.ground
  have all := counted_total first fresh (by omega)
  have state := ready.steady
  have order : s1.order = a.scopes.order := by rw [state.same]
  have cells : ∀ i, span s1 i = span a.scopes i := fun i => by rw [state.same]; rfl
  have sum : SourceReachedSettlement.total s1 s1.order.val =
      SourceReachedSettlement.total a.scopes a.scopes.order.val := by
    rw [order]
    unfold SourceReachedSettlement.total
    rw [List.map_congr_left (fun i _ => cells i)]
  have top : b1.work.val ≤ Usize.max := by scalar_tac
  have chosen := state.chosen
  have refused := state.refused
  have spans : ∀ i ∈ a.scopes.order.val, span a.scopes i ≤ 4194304 :=
    fun i hit => (counted first fresh i hit).trans few
  obtain ⟨u,h,_,m,done,left⟩ := finish_runs state.ground state.formation
    (fun i x hit => by rw [cells]; exact ready.formation.2 i x hit) state.limit state.stored
    (fun i hit => by rw [cells]; exact spans i (by rwa [← order]))
    (fun i hit => by rw [cells]; exact opens i (by rwa [← order]))
    (by rw [sum]; omega) (by rw [sum]; omega)
  obtain ⟨⟨_,_,_⟩,call,run⟩ := returned run
  cases Result.ok_injective (call.symm.trans done)
  cases Result.ok_injective run
  have begun := Native.extended (z := a.scopes) (opened start).2.1 extend
  have over := Native.looped (z := a.scopes) (a := l.prelude) (b := l.prelude) (e := l.prelude)
    a.program (alloc.vec.Vec.len a.scopes.order) a.scopes v ⟨v,v⟩ t q
    ⟨fun _ => rfl,begun,begun,begun⟩ _ loop
  exact ⟨⟨_,m,left,state.same,by omega⟩,by omega,spans,(Native.finished over.here done).1,
    (opened start).1 ▸ starting_room start good⟩

end RustM4.Configured.SourceScheduledResolution
