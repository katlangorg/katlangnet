import Proofs.M4.SourceSheetSignatureCostDomain

/-! Run the nonrecursive component. Each successful demand scan is
empty, and composition simply answers with the existing formals. The
storage request is still made, even when it asks for zero cells. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.rounds
open Configured.Idle (end_vec one)
open SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (into_iter)

variable {g h : graph.Graph} {s : scope.Scopes} {y : signature.System} {m t : budget.Meter}
  {b : Bool} {own : graph.Patterns} {n : Nat} {r r' : Reading}

def Width (g : graph.Graph) (own : graph.Patterns) (n : Nat) :=
  ∀ xs, graph.Graph.items g own = .ok xs → xs.val.length ≤ n

theorem singleSize : Slice.len keys = 1#usize := rfl

theorem freshReading (eq : y.equations = single (nominal own b))
    (run : Reading.new y = .ok r) :
    r.cells = single none := by
  obtain ⟨_,go,stop⟩ := singleIter (nominal own b)
  rw [Reading.new,eq,core.slice.Slice.iter,bind_ok,Reading.new_loop,go] at run
  simp only [bind_ok,uncurry_apply_pair,one] at run
  rw [Reading.new_loop,stop] at run
  simp only [bind_ok,uncurry_apply_pair] at run
  cases Result.ok_injective run
  rfl

theorem external (eq : y.equations = single (nominal own b)) (flags) :
    has_internal y keys flags = .ok false := by
  simp only [has_internal,singleSize,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    keys,fetch,singleGet,bind_ok,equation eq,recursive_read,into_iter,nominal]
  rw [recursive_read_loop,exhausted (end_vec signature.Read)]
  simp

private theorem demands (r : Reading) (g : graph.Graph) (m : budget.Meter) :
    Reading.demands r g (alloc.vec.Vec.deref (alloc.vec.Vec.new signature.Read)) m =
      .ok (some (alloc.vec.Vec.new _),m) := by
  obtain ⟨_,new,_⟩ := Ownership.empty Unit
  rw [Reading.demands,new,bind_ok,into_iter,bind_ok,Reading.demands_loop,
    exhausted (end_vec signature.Read)]
  simp

private theorem compose {a xs} (run : signature.shapes.compose g s (nominal own b)
    (alloc.vec.Vec.deref (alloc.vec.Vec.new signature.Answer)) = .ok (a,h))
    (get : graph.Graph.items h a.patterns = .ok xs) (bound : Width g own n) :
    h = g ∧ a.lifted = false ∧ xs.val.length ≤ n := by
  have zero : core.slice.Slice.is_empty (alloc.vec.Vec.deref
      (alloc.vec.Vec.new signature.Answer)) = .ok true := by simp [core.slice.Slice.is_empty]
  rw [signature.shapes.compose,zero,bind_ok] at run
  simp only [↓reduceIte] at run
  obtain ⟨v,read,run⟩ := returned run
  cases Result.ok_injective run
  rw [signature.shapes.answer] at read
  obtain ⟨_,_,read⟩ := returned read
  cases Result.ok_injective read
  exact ⟨rfl,rfl,bound _ get⟩

private theorem evaluate {answer} (eq : y.equations = single (nominal own b))
    (bound : Width g own n)
    (run : Reading.equation r g s y 0#usize m = .ok (answer,h,t)) :
    Bill m t 1 n ∧ h = g ∧ (t.failure = none → ∃ a, answer = some a ∧ a.lifted = false) := by
  have zero : alloc.vec.Vec.len (nominal own b).reads = 0#usize := rfl
  simp only [Reading.equation,equation eq,bind_ok,zero,increment,lift] at run
  obtain ⟨⟨ok,u⟩,pay,run⟩ := returned run
  cases ok
  · cases Result.ok_injective run
    exact ⟨(work pay).more le_rfl (Nat.zero_le _),rfl,fun clear => by
      cases (SourceSheetAnswers.spent pay).mpr clear⟩
  simp only [↓reduceIte,nominal,demands,bind_ok,uncurry_apply_pair] at run
  obtain ⟨⟨a,j⟩,combine,run⟩ := returned run
  obtain ⟨xs,get,run⟩ := returned run
  obtain ⟨same,flat,low⟩ := compose combine get bound
  subst j
  have limit : (core.num.Usize.saturating_add
      (core.num.Usize.saturating_sub (alloc.vec.Vec.len g.patterns) (alloc.vec.Vec.len g.patterns))
      (Slice.len xs)).val ≤ n := by
    rw [Structural.saturated,RustM3.sub_val,Nat.sub_self,Nat.zero_add]
    exact (Nat.min_le_right _ _).trans low
  obtain ⟨⟨ok,v⟩,alloc,run⟩ := returned run
  have bill : Bill m v 1 n := ((work pay).trans (store alloc)).more le_rfl
    (by simpa using limit)
  cases ok
  · cases Result.ok_injective run
    exact ⟨bill,rfl,fun clear => (allocated alloc clear).elim⟩
  cases Result.ok_injective run
  exact ⟨bill,rfl,fun _ => ⟨a,rfl,flat⟩⟩

private theorem step {v} (eq : y.equations = single (nominal own b)) (bound : Width g own n)
    (run : Reading.step r g s y keys m = .ok (v,r',h,t)) :
    Bill m t 1 n ∧ h = g ∧ r'.cells = r.cells ∧
      (t.failure = none → ∃ a, v = single (some a) ∧ a.lifted = false) := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [Reading.step,lift,bind_ok,into_iter,bind_ok,Reading.step_loop,go] at run
  obtain ⟨⟨w,j,u⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  simp only [bind_ok,uncurry_apply_pair] at loop
  obtain ⟨⟨answer,k,z⟩,compute,loop⟩ := returned loop
  obtain ⟨cost,same,full⟩ := evaluate eq bound compute
  cases answer with
  | none =>
    simp [core.option.Option.is_none] at loop
    obtain ⟨rfl,rfl,rfl⟩ := loop
    exact ⟨cost,same,rfl,fun clear => by obtain ⟨_,bad,_⟩ := full clear; cases bad⟩
  | some a =>
    simp [one] at loop
    rw [Reading.step_loop,stop] at loop
    simp only [bind_ok,uncurry_apply_pair] at loop
    cases Result.ok_injective loop
    refine ⟨cost,same,rfl,fun clear => ?_⟩
    obtain ⟨_,hit,flat⟩ := full clear
    cases Option.some.inj hit
    exact ⟨_,rfl,flat⟩

private theorem set {v} (cells : r.cells = single v) (x) :
    Reading.set r 0#usize x = .ok {r with cells := single x} := by
  have edit := singleEdit v
  have write := singleWrite v x
  simp only [alloc.vec.Vec.deref_mut] at edit write
  simp only [Reading.set,cells,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit,write]

private theorem reset {v} (cells : r.cells = single v) (x) :
    Reading.reset r keys x = .ok {r with cells := single x} := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [Reading.reset,into_iter,bind_ok,Reading.reset_loop,go]
  simp only [bind_ok,uncurry_apply_pair,set cells]
  rw [Reading.reset_loop,stop]
  simp

private theorem install {v} (cells : r.cells = single v) (x) :
    Reading.install r keys (alloc.vec.Vec.deref (single x)) = .ok {r with cells := single x} := by
  obtain ⟨_,go,stop⟩ := singleIndex 0#usize
  simp only [Reading.install,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  rw [Reading.install_loop,go]
  simp only [bind_ok,uncurry_apply_pair,fetch,singleGet,set cells]
  rw [Reading.install_loop,stop]
  simp

theorem component (eq : y.equations = single (nominal own b)) (bound : Width g own n)
    (cells : r.cells = single none)
    (run : Reading.component r g s y keys false m = .ok (r',h,t)) :
    Bill m t 1 n ∧ h = g ∧ (t.failure = none →
      ∃ a, Reading.get r' 0#usize = .ok (some a) ∧ a.lifted = false) := by
  rw [Reading.component] at run
  obtain ⟨initial,_,run⟩ := returned run
  rw [reset cells,bind_ok] at run
  obtain ⟨⟨v,q,k,z⟩,compute,run⟩ := returned run
  obtain ⟨cost,same,stable,full⟩ := step eq bound compute
  simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
  have clock : z = t ∧ k = h := by
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run; exact ⟨rfl,rfl⟩
  obtain ⟨time,graph⟩ := clock
  subst t h
  refine ⟨cost,same,fun clear => ?_⟩
  obtain ⟨a,yes,flat⟩ := full clear
  subst v
  simp only [singleLen,singleSize,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    install stable,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨a,by simp only [Reading.get,fetch,singleGet,bind_ok],flat⟩

end RustM4.Sheet.SourceSheetSignatureCost
