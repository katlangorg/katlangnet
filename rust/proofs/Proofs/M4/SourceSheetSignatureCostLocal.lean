import Proofs.M4.SourceSheetSignatureCostRound

/-! The single decision and its region. A failed clock can leave
a refusal. It also prevents the construction of any recovery regions. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.rounds signature.regions signature.components
open Configured.Idle (end_vec)
open SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (into_iter)

variable {g h : graph.Graph} {s : scope.Scopes} {y : signature.System} {m t : budget.Meter}
  {b : Bool} {own : graph.Patterns} {n : Nat} {r r' : Reading}
  {c d : signature.Selection} {part : Partition} {z : Regions} {result : Local}

def isolated : Regions :=
  ⟨single ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,none,.Selected false⟩,
   alloc.vec.Vec.new _,false⟩

theorem regions (eq : y.equations = single (nominal own b))
    (list : part.groups = single (single 0#usize)) (run : Regions.new part y = .ok z) :
    z = isolated := by
  obtain ⟨_,go,stop⟩ := singleIter (single 0#usize)
  obtain ⟨_,get,last⟩ := singleIter 0#usize
  simp only [Regions.new,list,core.slice.Slice.iter,bind_ok] at run
  rw [Regions.new_loop0,go] at run
  simp only [bind_ok,uncurry_apply_pair,Configured.Idle.one] at run
  rw [Regions.new_loop0,stop] at run
  simp only [bind_ok,uncurry_apply_pair] at run
  rw [Regions.new_loop1,go] at run
  simp only [bind_ok,uncurry_apply_pair,core.slice.Slice.iter] at run
  rw [Regions.new_loop1_loop0,get] at run
  simp only [bind_ok,uncurry_apply_pair] at run
  obtain ⟨v,loop,run⟩ := returned run
  obtain ⟨w,reg,loop⟩ := returned loop
  rw [Regions.new_loop1_loop0,last,bind_ok] at loop
  cases Result.ok_injective loop
  rw [Regions.new_loop1,stop,bind_ok] at run
  cases Result.ok_injective run
  rw [Regions.register] at reg
  obtain ⟨o,_,reg⟩ := returned reg
  cases o with
  | none => exact (Result.ok_injective reg).symm
  | some _ =>
    simp only [equation eq,bind_ok,nominal,core.slice.Slice.iter] at reg
    rw [Regions.register_loop,exhausted (end_vec signature.Read),bind_ok] at reg
    exact (Result.ok_injective reg).symm

theorem unblocked : Regions.blocked isolated 0#usize = .ok false := by
  rw [Regions.blocked,Regions.blocked_loop]
  simp [Regions.at,isolated,fetch,single,Configured.Idle.singleton]

private theorem edit {i p back} {a : Regions} (run : Regions.edit a i = .ok (p,back)) :
    ∀ q, (back q).entries = a.entries ∧ (back q).failed = a.failed := by
  rw [Regions.edit] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some _ => cases Result.ok_injective run; exact fun _ => ⟨rfl,rfl⟩

theorem mark (run : Regions.mark isolated 0#usize result = .ok z) :
    z.entries = alloc.vec.Vec.new _ ∧ (result = .Selected false → z.failed = false) := by
  rw [Regions.mark] at run
  obtain ⟨⟨p,back⟩,one,run⟩ := returned run
  cases result with
  | Selected b =>
    simp only [bind_ok,uncurry_apply_pair,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨(edit one _).1,fun _ => (edit one _).2⟩
  | Blocked _ | Refused _ _ =>
    simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨⟨_,_⟩,two,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨(edit two _).1.trans (edit one _).1,by simp⟩

def Flat (v : alloc.vec.Vec (Option signature.Answer)) :=
  ∃ x, v = single x ∧ ∀ a, x = some a → a.lifted = false

theorem flatNone : Flat (single none) := ⟨_,rfl,by simp⟩

structure Chosen (c d : signature.Selection) : Prop where
  system : d.system = c.system
  plans : d.plans = c.plans
  answers : Flat d.answers

private theorem record {a} (get : Reading.get r 0#usize = .ok (some a))
    (flat : a.lifted = false) (blank : c.answers = single none)
    (run : signature.select.Selection.record_local c r keys = .ok (d,r')) : Chosen c d := by
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [signature.select.Selection.record_local,into_iter,bind_ok,
    signature.select.Selection.record_local_loop,go] at run
  simp only [bind_ok,uncurry_apply_pair,get] at run
  obtain ⟨⟨u,v⟩,choice,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  rw [signature.select.Selection.record_local_loop,stop,bind_ok] at run
  cases Result.ok_injective run
  rw [signature.select.Selection.choose] at choice
  obtain ⟨_,_,choice⟩ := returned choice
  have read := singleEdit (none : Option signature.Answer)
  have write := singleWrite (none : Option signature.Answer) (some a)
  simp only [alloc.vec.Vec.deref_mut] at read write
  simp only [blank,lift,alloc.vec.Vec.deref_mut,read,write,bind_ok,uncurry_apply_pair] at choice
  cases Result.ok_injective choice
  exact ⟨rfl,rfl,_,rfl,by simpa using flat⟩

/-- There are no links to offer as alternatives. The singleton takes
the component branch directly, bypassing search and classification. -/
theorem decideLocal (eq : c.system.equations = single (nominal own b))
    (bound : Width g own n) (cells : r.cells = single none) (blank : c.answers = single none)
    (run : signature.select.Selection.local c g s r keys m = .ok (result,d,h,r',t)) :
    Bill m t 1 n ∧ h = g ∧ (t.failure = none → result = .Selected false ∧ Chosen c d) := by
  rw [signature.select.Selection.local] at run
  obtain ⟨dom,start,run⟩ := returned run
  obtain ⟨_,empty⟩ := domain eq start
  have zero : alloc.vec.Vec.len dom.links = 0#usize := by rw [empty]; rfl
  have few : ¬ 0#usize ≥ signature.select.LINKS := by simp [signature.select.LINKS]
  simp only [zero,few,↓reduceIte,singleSize,external eq,keys,bind_ok] at run
  obtain ⟨⟨j,q,v⟩,call,run⟩ := returned run
  obtain ⟨⟨w,k,u⟩,compute,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨cost,same,full⟩ := component eq bound cells compute
  obtain ⟨_,iter,run⟩ := returned run
  rw [into_iter] at iter
  cases Result.ok_injective iter
  obtain ⟨⟨_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨cost,same,fun clear => ?_⟩
  obtain ⟨a,get,flat⟩ := full clear
  obtain ⟨_,go,stop⟩ := singleIter 0#usize
  rw [signature.select.Selection.local_loop,go] at loop
  simp [get] at loop
  rw [signature.select.Selection.local_loop,stop] at loop
  simp only [bind_ok,uncurry_apply_pair] at loop
  obtain ⟨⟨_,_⟩,written,loop⟩ := returned loop
  cases Result.ok_injective loop
  exact ⟨rfl,record get flat blank written⟩

end RustM4.Sheet.SourceSheetSignatureCost
