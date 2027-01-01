import Proofs.M4.SourceSheetAnswers
import Proofs.M4.SourceEnteringSeats

/-! Charges in the extracted signature pass, relative to the Aeneas models.
Count requests at the call site, including the last request on a stopped path.
Only work and storage are needed on the worksheet fragment. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.SourceAnswering (level_iff)

variable {o : Opening} {m t u : budget.Meter} {w s a b : Nat}

/-- A trace with no lookup or entry requests. -/
def Bill (m t : budget.Meter) (w s : Nat) :=
  ∃ x y, Charges m t x 0 0 y ∧ x ≤ w ∧ y ≤ s

theorem Bill.zero (m) : Bill m m 0 0 := ⟨0,0,.zero m,le_rfl,le_rfl⟩

theorem Bill.more (h : Bill m t w s) (work : w ≤ a) (storage : s ≤ b) : Bill m t a b := by
  obtain ⟨x,y,h,r,l⟩ := h
  exact ⟨x,y,h,r.trans work,l.trans storage⟩

theorem Bill.trans (h : Bill m t w s) (k : Bill t u a b) : Bill m u (w+a) (s+b) := by
  obtain ⟨x,y,h,r,l⟩ := h
  obtain ⟨i,j,k,p,q⟩ := k
  exact ⟨x+i,y+j,h.trans k,Nat.add_le_add r p,Nat.add_le_add l q⟩

theorem work {i ok} (run : budget.Meter.spend m i = .ok (ok,t)) :
    Bill m t i.val 0 := ⟨_,_,.work run,le_rfl,le_rfl⟩

theorem store {i ok} (run : budget.Meter.allocate m i = .ok (ok,t)) :
    Bill m t 0 i.val := ⟨_,_,.store run,le_rfl,le_rfl⟩

def size (o : Opening) := o.l.program.nodes.val.length

theorem previous (a : Settled o) {i : graph.Instance} {l : scope.Level}
    (get : a.u.levels.val[i.val]? = some l) :
    ∃ v, o.s.scopes.levels.val[i.val]? = some v ∧
      Ownership.Settlement.position v = Ownership.Settlement.position l := by
  have eq := congrArg (fun ls : List scope.Level => ls[i.val]?)
    (Ownership.Settlement.tracks a.settle).levels.symm
  simp only [List.getElem?_map,get,Option.map_some] at eq
  exact Option.map_eq_some_iff.mp eq

open Ownership

private def count (s : scope.Scopes) (i : graph.Instance) :=
  (s.levels.val[i.val]?.map occurrences).getD 0

private theorem visits (o : Opening) :
    (o.s.scopes.order.val.map (count o.s.scopes)).sum ≤ size o := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,_,last,_,start,_,_,_,path,_,_,_,_,_,_,_,flags⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,_,path⟩ := path
  have cap : total occurrences last.levels.val ≤ size o :=
    Nat.le.intro (path.census start.census).visits
  have back : ∀ i, count o.s.scopes i = count last i := by
    intro i
    unfold count
    cases h : o.s.scopes.levels.val[i.val]? with
    | none =>
      rw [List.getElem?_eq_none (by rw [flags.length_eq]; exact List.getElem?_eq_none_iff.mp h)]
    | some l =>
      obtain ⟨v,read,eq⟩ := paired flags.flip h
      rw [read,eq]
      rfl
  rw [o.order.1.order,List.map_congr_left (fun i _ => back i)]
  apply le_trans _ cap
  unfold count
  cases h : o.c with
  | none =>
    obtain ⟨l,get,_⟩ := o.order.1.root
    obtain ⟨_,read,_⟩ := paired flags.flip get
    simp only [Option.map_none,Option.toList_none,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,read]
    exact at_most_total occurrences (List.mem_of_getElem? read)
  | some d =>
    obtain ⟨l,get,_⟩ := o.order.1.inner d h
    obtain ⟨v,read,_⟩ := paired flags.flip get
    obtain ⟨_,_,_,_,ne,_⟩ := (SourceSheetAnswers.way o).inner d h
    have nz : d.prop.body.val ≠ 0 := fun eq => ne (UScalar.eq_of_val_eq eq)
    simp only [Option.map_some,Option.toList_some,List.map_cons,List.map_nil]
    generalize d.prop.body.val = j at read nz ⊢
    cases j with
    | zero => contradiction
    | succ j =>
      cases ls : last.levels.val with
      | nil => simp [ls] at read
      | cons a xs =>
        rw [ls,List.getElem?_cons_succ] at read
        have small := at_most_total occurrences (List.mem_of_getElem? read)
        simp [read,total] at small ⊢
        exact small

private theorem fresh (a : Settled o) {i} (run : scope.Scopes.fresh a.u = .ok i) :
    i.val ≤ size o := by
  let s := a.u
  have bound : ∀ it xs (n : Usize), Rest it xs →
      scope.Scopes.fresh_loop it s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads n = .ok i →
      i.val ≤ n.val + (xs.map (count o.s.scopes)).sum := by
    intro it xs n rest
    induction xs generalizing it n with
    | nil =>
      rw [scope.Scopes.fresh_loop,exhausted rest,bind_ok]
      intro done
      cases Result.ok_injective done
      simp
    | cons j xs ih =>
      obtain ⟨next,step,tail⟩ := RustM2.more rest
      rw [scope.Scopes.fresh_loop,step,bind_ok]
      intro done
      obtain ⟨l,hit,done⟩ := returned done
      simp only [lift,bind_ok] at done
      have later := ih next _ tail done
      rw [Structural.saturated,alloc.vec.Vec.len_val] at later
      obtain ⟨v,old,eq⟩ := previous a (level_iff.mp hit)
      have same : count o.s.scopes j = l.occurrences.length := by
        unfold count
        rw [old]
        have moved := congrArg occurrences eq
        exact moved
      rw [List.map_cons,List.sum_cons,same]
      omega
  rw [scope.Scopes.fresh,core.slice.Slice.iter,bind_ok] at run
  have r : Rest ⟨alloc.vec.Vec.deref a.u.order,0⟩ a.u.order.val :=
    by simpa using rest_start (alloc.vec.Vec.deref a.u.order)
  have cost := bound _ _ _ r run
  rw [(Ownership.Settlement.tracks a.settle).order] at cost
  exact (show i.val ≤ (o.s.scopes.order.val.map (count o.s.scopes)).sum from by simpa using cost).trans
    (visits o)

/-- The successful allocation enters declaration. Neither failure branch
charges any further operation. -/
theorem analyze (a : Settled o) {y g z h}
    (run : signature.equations.System.analyze y g a.u a.f a.a = .ok (z,h,t)) :
    Bill a.a t (size o) (size o) ∧ (t.failure = none →
      signature.equations.System.declare y g a.u a.f = .ok (z,h)) := by
  rw [signature.equations.System.analyze] at run
  obtain ⟨i,read,run⟩ := returned run
  have low := fresh a read
  obtain ⟨⟨b,v⟩,pay,run⟩ := returned run
  cases b
  · cases Result.ok_injective run
    exact ⟨(work pay).more low (Nat.zero_le _),fun clear => by
      cases (SourceSheetAnswers.spent pay).mpr clear⟩
  obtain ⟨⟨c,k⟩,put,run⟩ := returned run
  have cost := ((work pay).trans (store put)).more (by simpa using low : i.val + 0 ≤ size o)
    (by simpa using low : 0 + i.val ≤ size o)
  cases c
  · cases Result.ok_injective run
    exact ⟨cost,fun clear => (allocated put clear).elim⟩
  obtain ⟨⟨_,_⟩,decl,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨cost,fun _ => decl⟩

/-- The opening caps the entire linked program. Its nodes alone suffice
for both nonzero estimates, even with the smaller word size. -/
theorem quarter (h : Bill m t (size o + 2) (size o + 8 + size o + 1)) : Quarter o m t := by
  obtain ⟨x,y,path,hw,hs⟩ := h
  obtain ⟨initial,_,_⟩ := SourceSheetExposure.allowance o.entry o.start
  have cap := o.size.2.1
  have wide : 4294967295 ≤ Usize.max := by scalar_tac
  unfold size at hw hs
  unfold HostRules.linkUnits at cap
  refine ⟨_,_,_,_,path,?_,by simp,by simp,?_⟩
  · rw [initial.work]
    unfold HostRules.nodeUnits
    omega
  rw [initial.storage]
  omega

end RustM4.Sheet.SourceSheetSignatureCost
