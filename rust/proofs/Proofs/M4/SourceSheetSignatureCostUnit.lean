import Proofs.M4.SourceSheetSignatureCostLocal

/-! The actual unit trace, including stopping before the local
decision, declining the component spend, and failed round requests. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.rounds signature.regions signature.components signature.select
open Configured.Idle (end_vec)

variable {g h : graph.Graph} {s : scope.Scopes} {m t : budget.Meter}
  {b : Bool} {own : graph.Patterns} {n : Nat} {r r' : Reading}
  {c d : signature.Selection} {part : Partition} {z : Regions}

private def result (c : signature.Selection) (g : graph.Graph) (r : Reading) (m : budget.Meter)
    (part : Partition) (z : Regions) :=
  (c,g,r,m.work,m.reads,m.entries,m.storage,m.max_work,m.max_reads,m.max_entries,
    m.max_storage,m.failure,m.cancel_at,part,z)

private theorem next (list : part.groups = single (single 0#usize)) (c g s r m z) :
    Selection.unit_loop0 c g s r m part z 1#usize = .ok (result c g r m part z) := by
  rw [Selection.unit_loop0]
  simp [fetch,list,single,Configured.Idle.singleton,result]

private theorem initial {v} (list : part.groups = single (single 0#usize))
    (eq : c.system.equations = single (nominal own b))
    (bound : Width g own n) (cells : r.cells = single none) (blank : c.answers = single none)
    (run : Selection.unit_loop0 c g s r m part isolated 0#usize = .ok v) :
    ∃ d r' t z, result d g r' t part z = v ∧ Bill m t 2 n ∧ z.entries = alloc.vec.Vec.new _ ∧
      (t.failure = none → z.failed = false ∧ Chosen c d) := by
  rw [Selection.unit_loop0] at run
  dsimp only at run
  split at run
  case isFalse bad =>
    exact ⟨c,r,m,isolated,Result.ok_injective run,
      (Bill.zero _).more (Nat.zero_le _) (Nat.zero_le _),rfl,fun clear => by simp [clear] at bad⟩
  simp only [list,fetch,singleGet,singleLen,bind_ok] at run
  obtain ⟨⟨ok,u⟩,pay,run⟩ := returned run
  have work₁ : Bill m u 1 0 := work pay
  cases ok
  · simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry_apply_pair,lift,increment,
      next list] at run
    exact ⟨c,r,u,isolated,Result.ok_injective run,work₁.more (by decide) (Nat.zero_le _),rfl,
      fun clear => by cases (SourceSheetAnswers.spent pay).mpr clear⟩
  simp only [↓reduceIte,unblocked,bind_ok,uncurry_apply_pair,Bool.false_eq_true,lift,
    increment,next list] at run
  obtain ⟨⟨d,h,q,t,z⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨⟨out,a,k,w,l⟩,decideAt,call⟩ := returned call
  obtain ⟨x,write,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨cost,same,full⟩ := decideLocal eq bound cells blank decideAt
  obtain ⟨empty,keep⟩ := mark write
  subst h
  exact ⟨_,_,_,_,rfl,by simpa using work₁.trans cost,empty,fun clear =>
    ⟨keep (full clear).1,(full clear).2⟩⟩

theorem unit (eq : c.system.equations = single (nominal own b)) (bound : Width g own n)
    (cells : r.cells = single none) (blank : c.answers = single none)
    (run : Selection.unit c g s r keys m = .ok (d,h,r',t)) :
    Bill m t 2 n ∧ h = g ∧ (t.failure = none → Chosen c d) := by
  rw [Selection.unit] at run
  obtain ⟨dom,start,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨part,build,run⟩ := returned run
  have one := groups eq (domain eq start).1 build
  obtain ⟨reg,init,run⟩ := returned run
  have same := regions eq one init
  subst reg
  obtain ⟨v,loop,run⟩ := returned run
  obtain ⟨a,q,u,z,rfl,cost,empty,full⟩ := initial one eq bound cells blank loop
  simp only [result,uncurry_apply_pair] at run
  obtain ⟨w,collect,run⟩ := returned run
  have no : w = z := by
    cases clock : u.failure with
    | none =>
      simp [clock,Regions.collect,(full clock).1] at collect
      exact collect.symm
    | some _ => simp [clock] at collect; exact collect.symm
  subst w
  rw [empty,core.slice.Slice.iter,bind_ok,Selection.unit_loop1,exhausted (end_vec Region),
    bind_ok] at run
  have eqn : (a,g,q,u) = (d,h,r',t) := Result.ok_injective run
  cases eqn
  exact ⟨cost,rfl,fun clear => (full clear).2⟩

end RustM4.Sheet.SourceSheetSignatureCost
