import Proofs.M4.SourceSelectingBase
import Proofs.M4.SourceChoosingItems

/-! The choice inside one domain. It sets aside the links that no reading can
depend on, and searches with the others. The two tables have at most one
entry for each equation and each read. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {y : signature.System} {M N P n : Nat} {r : signature.rounds.Reading}
  {m : budget.Meter} {d : signature.components.Domain} {p : signature.components.Partition}
  {xs : List Key} {U : Nat → Prop} {l : scope.Index Unit}

/-- A table whose keys are known names, with room for one entry of each name. -/
private def Bag (U : Nat → Prop) (l : scope.Index Unit) (n : Nat) : Prop := ∃ ws, Pool U l ws n

private theorem bag_runs (b : Bag U l n) (room : n < Usize.max) {x : Usize} (known : U x.val) :
    scope.Index.insert l x 0#usize () ⦃ _f u => Bag U u n ⦄ := by
  obtain ⟨ws,p⟩ := b
  refine WP.spec_mono (p.insert room known) ?_
  rintro ⟨fresh,u⟩ ok
  cases fresh with
  | true => exact ⟨_,(by simpa using ok : _ ∧ _).2⟩
  | false => exact ⟨_,by simpa using ok⟩

/-- The guards of all reads. -/
private def guards (y : signature.System) : List Nat :=
  y.equations.val.flatMap fun e => e.reads.val.filterMap fun r => r.guard.map UScalar.val

private theorem guards_few (y : signature.System) : (guards y).length ≤ reads y := by
  unfold guards reads
  rw [List.length_flatMap]
  exact List.sum_le_sum fun e _ => List.length_filterMap_le _ _

/-- The name of an equation or of a guard. -/
private def Name (y : signature.System) (x : Nat) : Prop := x < y.equations.val.length ∨ x ∈ guards y

private theorem named_guard {e : signature.Equation} (mem : e ∈ y.equations.val) {x : signature.Read}
    (here : x ∈ e.reads.val) {q : Key} (guard : x.guard = some q) : Name y q.val :=
  .inr (List.mem_flatMap.mpr ⟨e,mem,List.mem_filterMap.mpr ⟨x,here,by simp [guard]⟩⟩)

private theorem seeds_runs (c : Cells g y r) (parted : Parted xs p) {k : Key} (known : U k.val)
    (room : n < Usize.max) : ∀ (rs : List signature.Read) (it : Iter signature.Read) (live : scope.Index Unit),
      Rest it rs → Bag U live n →
      (∀ x ∈ rs, Aimed g y.equations.val.length x.target ∧ ∀ q, x.guard = some q → U q.val) →
      signature.select.Domain.influential_loop0_loop0 it g r p live k ⦃ u => Bag U u n ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it live rest bag ok
    rw [signature.select.Domain.influential_loop0_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl bag
  | cons x rs ih =>
    intro it live rest bag ok
    obtain ⟨it',next,rest'⟩ := more rest
    obtain ⟨aimed,guard⟩ := ok x (by simp)
    have tail := fun z h => ok z (List.mem_cons_of_mem _ h)
    rw [signature.select.Domain.influential_loop0_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine via (fun q => Bag U q.1 n ∧ q.2 = it') ?_ ?_
    · cases own : x.guard with
      | none => exact returns rfl ⟨bag,rfl⟩
      | some q =>
        dsimp only
        step with reading_relevant_runs c parted aimed as ⟨b⟩
        refine via (fun z => Bag U z n) ?_ fun z ok => returns rfl ⟨ok,rfl⟩
        split
        · step with bag_runs bag room (guard q own) as ⟨f,z,ok⟩
          exact ok
        · exact returns rfl bag
    rintro ⟨live1,it2⟩ ⟨bag1,same⟩
    simp only at bag1 same
    subst same
    simp only [uncurry_apply_pair]
    cases target : x.target with
    | External ps => exact ih _ live1 rest' bag1 tail
    | Equation dest =>
      have low : dest.val < y.equations.val.length := by rw [target] at aimed; exact aimed
      dsimp only
      step with home_runs parted dest as ⟨o⟩
      cases o <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false]
      · step with reading_pending_runs r dest as ⟨b⟩
        split
        · step with bag_runs bag1 room known as ⟨f,z,ok⟩
          exact ih _ z rest' ok tail
        · step with reading_get_runs c low as ⟨o2,_⟩
          cases o2 <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false]
          · step with bag_runs bag1 room known as ⟨f,z,ok⟩
            exact ih _ z rest' ok tail
          · exact ih _ live1 rest' bag1 tail
      · exact ih _ live1 rest' bag1 tail

private theorem seeded_runs (c : Cells g y r) (fits : Fit g y) (parted : Parted xs p) (room : n < Usize.max) :
    ∀ (ks : List Key) (it : Iter Key) (live : scope.Index Unit), Rest it ks → Bag (Name y) live n →
      (∀ k ∈ ks, k.val < y.equations.val.length) →
      signature.select.Domain.influential_loop0 it g y r p live ⦃ u => Bag (Name y) u n ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it live rest bag low
    rw [signature.select.Domain.influential_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl bag
  | cons k ks ih =>
    intro it live rest bag low
    obtain ⟨it',next,rest'⟩ := more rest
    have here := low k (by simp)
    rw [signature.select.Domain.influential_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with equation_fit fits here as ⟨e,read,_,_,ok⟩
    simp only [core.slice.Slice.iter,bind_ok]
    have mem := List.mem_of_getElem? read
    step with seeds_runs (U := Name y) c parted (k := k) (.inl here) room e.reads.val ⟨alloc.vec.Vec.deref e.reads,0⟩ live
      (by simpa using rest_start (alloc.vec.Vec.deref e.reads)) bag
      (fun x h => ⟨(ok x h).2.2,fun q own => named_guard mem h own⟩) as ⟨live1,bag1⟩
    exact ih it' live1 rest' bag1 fun k h => low k (by simp [h])

private theorem spreads_runs (v : alloc.vec.Vec Bool) (room : n < Usize.max) :
    ∀ (rs : List signature.Read) (it : Iter signature.Read) (live : scope.Index Unit), Rest it rs →
      Bag U live n → (∀ x ∈ rs, ∀ q, x.target = .Equation q → U q.val) →
      signature.select.Domain.influential_loop1_loop0_loop0 it v live ⦃ u => Bag U u n ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it live rest bag ok
    rw [signature.select.Domain.influential_loop1_loop0_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl bag
  | cons x rs ih =>
    intro it live rest bag ok
    obtain ⟨it',next,rest'⟩ := more rest
    have tail := fun z h => ok z (List.mem_cons_of_mem _ h)
    rw [signature.select.Domain.influential_loop1_loop0_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    cases target : x.target with
    | External ps => exact ih it' live rest' bag tail
    | Equation dest =>
      dsimp only
      step with active_runs as ⟨b⟩
      split
      · step with bag_runs bag room (ok x (by simp) dest target) as ⟨f,z,bag1⟩
        exact ih it' z rest' bag1 tail
      · exact ih it' live rest' bag tail

private theorem spreads_runs' (v : alloc.vec.Vec Bool) (room : n < Usize.max) :
    ∀ (rs : List signature.Read) (it : Iter signature.Read) (live : scope.Index Unit), Rest it rs →
      Bag U live n → (∀ x ∈ rs, ∀ q, x.target = .Equation q → U q.val) →
      signature.select.Domain.influential_loop1_loop0_loop1 it v live ⦃ u => Bag U u n ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it live rest bag ok
    rw [signature.select.Domain.influential_loop1_loop0_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl bag
  | cons x rs ih =>
    intro it live rest bag ok
    obtain ⟨it',next,rest'⟩ := more rest
    have tail := fun z h => ok z (List.mem_cons_of_mem _ h)
    rw [signature.select.Domain.influential_loop1_loop0_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    cases target : x.target with
    | External ps => exact ih it' live rest' bag tail
    | Equation dest =>
      dsimp only
      step with active_runs as ⟨b⟩
      split
      · step with bag_runs bag room (ok x (by simp) dest target) as ⟨f,z,bag1⟩
        exact ih it' z rest' bag1 tail
      · exact ih it' live rest' bag tail

private theorem members_runs (fits : Fit g y) (v : alloc.vec.Vec Bool) (cyclic : Bool) (room : n < Usize.max) :
    ∀ (ks : List Key) (it : Iter Key) (live : scope.Index Unit), Rest it ks → Bag (Name y) live n →
      (∀ k ∈ ks, k.val < y.equations.val.length) →
      signature.select.Domain.influential_loop1_loop0 it y v live cyclic ⦃ u => Bag (Name y) u n ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it live rest bag low
    rw [signature.select.Domain.influential_loop1_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl bag
  | cons k ks ih =>
    intro it live rest bag low
    obtain ⟨it',next,rest'⟩ := more rest
    have here := low k (by simp)
    have tail : ∀ k ∈ ks, k.val < y.equations.val.length := fun k h => low k (by simp [h])
    rw [signature.select.Domain.influential_loop1_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    have aims : ∀ e : signature.Equation, (∀ r ∈ e.reads.val, r.reference.val < g.nodes.val.length ∧
        r.identity.val < g.bodies.val.length ∧ Aimed g y.equations.val.length r.target) →
        ∀ x ∈ e.reads.val, ∀ q, x.target = .Equation q → Name y q.val := by
      intro e ok x mem q target
      have := (ok x mem).2.2
      rw [target] at this
      exact .inl this
    split
    · step with bag_runs bag room (x := k) (.inl here) as ⟨f,live1,bag1⟩
      step with equation_fit fits here as ⟨e,read,_,_,ok⟩
      simp only [core.slice.Slice.iter,bind_ok]
      step with spreads_runs v room e.reads.val ⟨alloc.vec.Vec.deref e.reads,0⟩ live1
        (by simpa using rest_start (alloc.vec.Vec.deref e.reads)) bag1 (aims e ok) as ⟨live2,bag2⟩
      exact ih it' live2 rest' bag2 tail
    · obtain ⟨ws,pool⟩ := id bag
      step with looked pool.table k 0#usize as ⟨o⟩
      cases o <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_true,ite_false]
      · exact ih it' live rest' bag tail
      · step with bag_runs bag room (x := k) (.inl here) as ⟨f,live1,bag1⟩
        step with equation_fit fits here as ⟨e,read,_,_,ok⟩
        simp only [core.slice.Slice.iter,bind_ok]
        step with spreads_runs' v room e.reads.val ⟨alloc.vec.Vec.deref e.reads,0⟩ live1
          (by simpa using rest_start (alloc.vec.Vec.deref e.reads)) bag1 (aims e ok) as ⟨live2,bag2⟩
        exact ih it' live2 rest' bag2 tail

private theorem parts_runs (fits : Fit g y) (r : signature.rounds.Reading) (v : alloc.vec.Vec (alloc.vec.Vec Key))
    (low : ∀ w ∈ v.val, ∀ k ∈ w.val, k.val < y.equations.val.length) (room : n < Usize.max) :
    ∀ (z : Nat) (i : Usize) (live : scope.Index Unit), i.val = z → i.val ≤ v.val.length → Bag (Name y) live n →
      signature.select.Domain.influential_loop1 y r v live i ⦃ u => Bag (Name y) u n ⦄ := by
  intro z
  induction z with
  | zero =>
    intro i live eq most bag
    have : i = 0#usize := UScalar.eq_of_val_eq (by simpa using eq)
    subst this
    rw [signature.select.Domain.influential_loop1.eq_def]
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact returns rfl bag
  | succ z ih =>
    intro i live eq most bag
    rw [signature.select.Domain.influential_loop1.eq_def]
    have other : (i != 0#usize) = true := by
      simp only [bne_iff_ne,ne_eq]
      rintro rfl
      simp at eq
    have back := lowered i
    obtain ⟨w,read⟩ : ∃ w, v.val[i.val-1]? = some w := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have inside := low w (List.mem_of_getElem? read)
    simp only [other,ite_true,lift,bind_ok,deref_val,fetch,back,read]
    step with internal_read_runs (ks := alloc.vec.Vec.deref w) fits (by simpa using inside) as ⟨b⟩
    simp only [core.slice.Slice.iter,bind_ok]
    step with members_runs fits r.classes b room w.val ⟨alloc.vec.Vec.deref w,0⟩ live
      (by simpa using rest_start (alloc.vec.Vec.deref w)) bag inside as ⟨live1,bag1⟩
    exact ih _ live1 (by rw [back]; omega) (by rw [back]; omega) bag1

/-- The equations whose choice can matter have at most one entry each. -/
private theorem influential_runs (c : Cells g y r) (fits : Fit g y) (room : Space g y M N P)
    (dom : Domained y d) (parted : Parted d.keys.val p) :
    signature.select.Domain.influential d g y r p ⦃ u => Aligned u ⦄ := by
  have few := guards_few y
  have keys := room.keys
  have reads := room.reads
  unfold signature.select.Domain.influential
  step with Pool.fresh (Name y) (List.range y.equations.val.length ++ guards y) (by
    intro x h
    rcases h with h | h
    · exact List.mem_append_left _ (List.mem_range.mpr h)
    · exact List.mem_append_right _ h) as ⟨live,pool⟩
  have start : Bag (Name y) live (List.range y.equations.val.length ++ guards y).length := ⟨_,pool⟩
  have small : (List.range y.equations.val.length ++ guards y).length < Usize.max := by
    simp only [List.length_append,List.length_range]
    omega
  simp only [core.slice.Slice.iter,bind_ok]
  step with seeded_runs c fits parted small d.keys.val ⟨alloc.vec.Vec.deref d.keys,0⟩ live
    (by simpa using rest_start (alloc.vec.Vec.deref d.keys)) start dom.low as ⟨live1,bag1⟩
  refine WP.spec_mono (parts_runs fits r p.groups (fun w mem k h => dom.low k (parted.member mem k h)) small
    _ _ live1 rfl (by simp) bag1) ?_
  rintro u ⟨ws,last⟩
  exact last.table

private theorem fixes_runs : ∀ (ks : List Key) (it : Iter Key) (r : signature.rounds.Reading), Rest it ks →
    Cells g y r → signature.select.Domain.search_loop0 it r ⦃ q => Cells g y q ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it r rest c
    rw [signature.select.Domain.search_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl c
  | cons k ks ih =>
    intro it r rest c
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.select.Domain.search_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with reading_fix_runs c k (some true) as ⟨q,c1⟩
    exact ih it' q rest' c1

private theorem watches_runs (c : Cells g y r) (parted : Parted xs p) {live : scope.Index Unit}
    (table : Aligned live) (k : Key) : ∀ (rs : List signature.Read) (it : Iter signature.Read)
      (seen : scope.Index Unit), Rest it rs → Aligned seen → seen.entries.val.length + rs.length ≤ Usize.max →
      (∀ x ∈ rs, Aimed g y.equations.val.length x.target) →
      signature.select.Domain.search_loop1_loop0 it g r.consulted r.classes r.cells r.unassigned r.waiting
        r.rounds r.classifications p live seen k ⦃ u => Aligned u ∧
          u.entries.val.length ≤ seen.entries.val.length + rs.length ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it seen rest ok room aimed
    rw [signature.select.Domain.search_loop1_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,by simp⟩
  | cons x rs ih =>
    intro it seen rest ok room aimed
    obtain ⟨it',next,rest'⟩ := more rest
    have tail := fun z h => aimed z (List.mem_cons_of_mem _ h)
    simp only [List.length_cons] at room ⊢
    rw [signature.select.Domain.search_loop1_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    have same : ∀ u : scope.Index Unit, Aligned u → u.entries.val.length ≤ seen.entries.val.length + 1 →
        signature.select.Domain.search_loop1_loop0 it' g r.consulted r.classes r.cells r.unassigned r.waiting
          r.rounds r.classifications p live u k ⦃ u => Aligned u ∧
            u.entries.val.length ≤ seen.entries.val.length + (rs.length + 1) ⦄ := by
      intro u ok' few
      refine WP.spec_mono (ih it' u rest' ok' (by omega) tail) ?_
      rintro z ⟨ok2,few2⟩
      exact ⟨ok2,by omega⟩
    cases x.guard with
    | none => exact same seen ok (by omega)
    | some q =>
      dsimp only
      refine via _ (reading_relevant_runs (r := r) c parted (aimed x (by simp))) ?_
      intro b _
      split
      · step with looked table k 0#usize as ⟨o⟩
        cases o <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_true,ite_false]
        · step with noted ok q 1#usize () (by omega) as ⟨f,u,ok',few⟩
          exact same u ok' few
        · step with noted ok q 0#usize () (by omega) as ⟨f,u,ok',few⟩
          exact same u ok' few
      · exact same seen ok (by omega)

private theorem watched_runs (c : Cells g y r) (fits : Fit g y) (parted : Parted xs p) {live : scope.Index Unit}
    (table : Aligned live) : ∀ (ks : List Key) (it : Iter Key) (seen : scope.Index Unit), Rest it ks →
      Aligned seen → seen.entries.val.length + toll y ks ≤ Usize.max →
      (∀ k ∈ ks, k.val < y.equations.val.length) →
      signature.select.Domain.search_loop1 it g y r.consulted r.classes r.cells r.unassigned r.waiting
        r.rounds r.classifications p live seen ⦃ u => Aligned u ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it seen rest ok room low
    rw [signature.select.Domain.search_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons k ks ih =>
    intro it seen rest ok room low
    obtain ⟨it',next,rest'⟩ := more rest
    rw [signature.select.Domain.search_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with equation_fit fits (low k (by simp)) as ⟨e,read,_,_,good⟩
    rw [toll_cons y k ks read] at room
    simp only [core.slice.Slice.iter,bind_ok]
    step with watches_runs c parted table k e.reads.val ⟨alloc.vec.Vec.deref e.reads,0⟩ seen
      (by simpa using rest_start (alloc.vec.Vec.deref e.reads)) ok (by omega)
      (fun x h => (good x h).2.2) as ⟨u,ok',few⟩
    exact ih it' u rest' ok' (by omega) fun k h => low k (by simp [h])

private theorem needed_runs {seen : scope.Index Unit} (table : Aligned seen) {ls : List Key}
    (small : ls.length ≤ Usize.max) : ∀ (ks : List Key) (it : Iter Key) (r : signature.rounds.Reading) (b : Bool)
      (v : alloc.vec.Vec Key) (before : List Key), Rest it ks → before ++ ks = ls → v.val.Sublist before →
      Cells g y r → signature.select.Domain.search_loop2 it r b seen v ⦃ q _b w => Cells g y q ∧
        w.val.Sublist ls ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it r b v before rest eq sub c
    rw [signature.select.Domain.search_loop2.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨c,by rw [←eq]; simpa using sub⟩
  | cons k ks ih =>
    intro it r b v before rest eq sub c
    obtain ⟨it',next,rest'⟩ := more rest
    have eq' : (before ++ [k]) ++ ks = ls := by simpa using eq
    have few := sub.length_le
    have total := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at total
    rw [signature.select.Domain.search_loop2.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with looked table k 0#usize as ⟨o⟩
    cases o <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_true,ite_false]
    · step with reading_fix_runs c k (some false) as ⟨q,c1⟩
      have sub' := sub.trans (List.sublist_append_left before [k])
      split
      · exact ih it' q true v _ rest' eq' sub' c1
      · step with looked table k 1#usize as ⟨o2⟩
        exact ih it' q _ v _ rest' eq' sub' c1
    · obtain ⟨w,push,grown⟩ := RustM2.push v k (by omega)
      rw [push,bind_ok]
      exact ih it' r b w _ rest' eq' (by rw [grown]; exact sub.append (List.Sublist.refl _)) c

private theorem finals_runs {v : alloc.vec.Vec (Option signature.Answer)} (ok : Stocked g v.val) :
    ∀ (ks : List Key) (it : Cursor Key) (r : signature.rounds.Reading), Rest it.iter ks →
      it.count.val + ks.length ≤ Usize.max → Cells g y r →
      signature.select.Domain.search_loop3 it r v ⦃ q => Cells g y q ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it r rest count c
    rw [signature.select.Domain.search_loop3.eq_def,last rest,bind_ok]
    exact returns rfl c
  | cons k ks ih =>
    intro it r rest count c
    obtain ⟨it',next,rest',step⟩ := advance rest count
    simp only [List.length_cons] at count
    rw [signature.select.Domain.search_loop3.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
    cases read : v.val[it.count.val]? with
    | none => exact ih it' r rest' (by omega) c
    | some o =>
      dsimp only
      step with reading_final_runs c k (o := o) (fun a eq => ok a (eq ▸ List.mem_of_getElem? read)) as ⟨q,c1⟩
      exact ih it' q rest' (by omega) c1

private theorem empty_runs {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.is_empty v ⦃ _b => True ⦄ :=
  returns rfl trivial

/-- The choice inside one domain. The chosen lists are stored. -/
theorem search_runs (ok : Live g s f t R y M N P m r) (dom : Domained y d)
    (links : d.links.val.Sublist d.keys.val) :
    signature.select.Domain.search d g s y r m ⦃ v h q u => Solved M N P y g m h q u ∧
      Stocked h v.chosen.val ⦄ := by
  have few := domain_few dom
  have keys := ok.room.keys
  have sums := ok.room.reads
  have once := toll_le dom.once dom.low
  unfold signature.select.Domain.search
  step with empty_runs as ⟨b⟩
  split
  · exact solve_runs composing comparing ok dom links
  simp only [core.slice.Slice.iter,bind_ok]
  step with fixes_runs d.links.val ⟨alloc.vec.Vec.deref d.links,0⟩ r
    (by simpa using rest_start (alloc.vec.Vec.deref d.links)) ok.cells as ⟨r1,c1⟩
  step with groups_runs ok.fits dom (by omega) (by omega) as ⟨p,parted⟩
  step with influential_runs c1 ok.fits ok.room dom parted as ⟨live,table⟩
  obtain ⟨seen,start,aligned,empty,_⟩ := Ownership.empty Unit
  rw [start,bind_ok]
  step with watched_runs c1 ok.fits parted table d.keys.val ⟨alloc.vec.Vec.deref d.keys,0⟩ seen
    (by simpa using rest_start (alloc.vec.Vec.deref d.keys)) aligned (by rw [empty]; simp; omega) dom.low
    as ⟨seen1,table1⟩
  step with needed_runs (g := g) (y := y) table1 (ls := d.links.val) d.links.property d.links.val
    ⟨alloc.vec.Vec.deref d.links,0⟩ r1 false (alloc.vec.Vec.new Key) []
    (by simpa using rest_start (alloc.vec.Vec.deref d.links)) rfl (by simp) c1 as ⟨r2,replay,w,c2,sub⟩
  have start2 := ok.stays (.refl m) c2
  have live2 := ok.next start2
  have dom2 : Domained y {d with links := w} := ⟨dom.once,dom.low,dom.places⟩
  step with solve_runs composing comparing live2 dom2 (sub.trans links) as ⟨v,h,r3,u,solved,stored⟩
  have first := start2.trans solved
  have stop : Solved M N P y g m h r3 u ∧ Stocked h v.chosen.val := ⟨first,stored⟩
  split
  · split
    · step with empty_runs as ⟨b2⟩
      split
      · exact returns rfl stop
      · simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
          core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
        step with finals_runs stored d.keys.val ⟨⟨alloc.vec.Vec.deref d.keys,0⟩,0#usize⟩ r3
          (by simpa using rest_start (alloc.vec.Vec.deref d.keys)) (by simp) solved.cells as ⟨r4,c4⟩
        have live3 := live2.next solved
        have start3 := live3.stays (.refl u) c4
        step with classify_runs composing comparing (live3.next start3) dom2 as ⟨r5,h5,u5,solved5⟩
        step with reading_snapshot_runs (ks := alloc.vec.Vec.deref d.keys) solved5.cells
          (by simpa using dom.low) as ⟨z,_,stored5⟩
        exact ⟨first.trans (start3.trans solved5),stored5⟩
    · exact returns rfl stop
  · exact returns rfl stop

end RustM4.Configured.SourceSelecting
