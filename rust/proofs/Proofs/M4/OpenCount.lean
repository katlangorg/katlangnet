import Proofs.M4.OpenMeter
import Proofs.M4.OpenIntersection

/-! A scan bills the tested entries up to the second positive answer.
On exhaustion it returns a partial count that the caller must discard. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {n : graph.Name}
variable {i : graph.Instance} {a : Summary} {c : Changes}
variable {look : graph.Instance → Option graph.Member} {j stop : Usize}

def tally : List graph.Member → opens.Count
  | [] => .None
  | [m] => .One m
  | _::_::_ => .Several

private theorem reorder {xs ys} (perm : List.Perm xs ys) : tally xs = tally ys := by
  have same := perm.length_eq
  match xs,ys with
  | [],[] => rfl
  | [x],[y] => simp at perm; rw [perm]
  | _::_::_,_::_::_ => rfl
  | [],_::_ | _::_,[] | [_],_::_::_ | _::_::_,[_] => simp at same

private theorem oneRead (aligned : Aligned s.properties) (table : Aligned f.offered)
    (reads : ∀ k, Shown g s f k n (look k)) (lt : j < stop)
    (o : Option graph.Instance) (atJ : opens.Facts.candidate f i n j = .ok o)
    (paid : (charge c).reads.val ≤ (charge c).allowance.val)
    (prior : Option graph.Member) :
    opens.Facts.count_loop f g s i n c stop (tally prior.toList) j =
      match o.bind look,prior with
      | some _,some _ => .ok (.Several,charge c)
      | hit,_ => opens.Facts.count_loop f g s i n (charge c) stop
          (tally (prior.or hit).toList) (core.num.Usize.saturating_add j 1#usize) := by
  rw [opens.Facts.count_loop.eq_def]
  simp only [lt,↓reduceIte,charged,paid,decide_true,bind_ok,uncurry_apply_pair,atJ]
  cases o with
  | none => cases prior <;> simp [lift,tally]
  | some k =>
    simp only [Option.bind_some,(reads k).run aligned table,bind_ok]
    cases prior <;> cases look k <;> simp [lift,tally]

theorem countOffers (aligned : Aligned s.properties) (table : Aligned f.offered)
    (reads : ∀ k, Shown g s f k n (look k)) (xs : List (Option graph.Instance))
    (endAt : j.val + xs.length = stop.val)
    (next : ∀ k : Usize, ∀ h o, k.val = j.val + h → xs[h]? = some o →
      opens.Facts.candidate f i n k = .ok o)
    (prior : Option graph.Member) (c : Changes) :
    ∃ r d, opens.Facts.count_loop f g s i n c stop (tally prior.toList) j = .ok (r,d) ∧
      Bill c d xs.length ∧ (d.reads.val ≤ d.allowance.val →
        r = tally (prior.toList ++ xs.filterMap fun o => o.bind look)) := by
  induction xs generalizing j prior c with
  | nil =>
    have doneAt : ¬ j < stop := by simp [UScalar.lt_equiv] at *;omega
    refine ⟨tally prior.toList,c,?_,Bill.same _ _,by simp⟩
    rw [opens.Facts.count_loop.eq_def]
    simp [doneAt]
  | cons o xs ih =>
    simp only [List.length_cons] at endAt
    have lt : j < stop := by rw [UScalar.lt_equiv];omega
    by_cases paid : (charge c).reads.val ≤ (charge c).allowance.val
    swap
    · refine ⟨tally prior.toList,charge c,?_,(Bill.same _ xs.length).step,fun ok => (paid ok).elim⟩
      rw [opens.Facts.count_loop.eq_def]
      simp [lt,charged,paid]
    have first := next j 0 o rfl rfl
    rw [oneRead aligned table reads lt o first paid]
    let k := core.num.Usize.saturating_add j 1#usize
    have inc : k.val = j.val + 1 := by
      have lim : stop.val ≤ Usize.max := by scalar_tac
      simp [k,Structural.saturated]
      omega
    have tail : ∀ q : Usize, ∀ h p, q.val = k.val + h → xs[h]? = some p →
        opens.Facts.candidate f i n q = .ok p := by
      intro q h p eq atQ
      exact next q (h+1) p (by omega) atQ
    have rest := ih (j := k) (by omega) tail
    cases hit : o.bind look with
    | none =>
      obtain ⟨r,d,run,cost,eq⟩ := rest prior (charge c)
      refine ⟨r,d,by simpa using run,cost.step,?_⟩
      simpa [hit] using eq
    | some m =>
      cases prior with
      | none =>
        obtain ⟨r,d,run,cost,eq⟩ := rest (some m) (charge c)
        refine ⟨r,d,run,cost.step,?_⟩
        simpa [hit] using eq
      | some p => exact ⟨_,charge c,rfl,(Bill.same _ xs.length).step,by simp [hit,tally]⟩

theorem search (aligned : Aligned s.properties) (known : Indexed g s) (table : Aligned f.offered)
    (index : OpenTables g s f n) (read : f.summaries.val[i.val]? = some a) (c : Changes) :
    ∃ stop ms r d, opens.Facts.breadth f i n = .ok stop ∧ stop.val + 1 ≤ scanBound f n ∧
      Offers g s f n a.providers.val ms ∧ opens.Facts.count f g s i n c = .ok (r,d) ∧
      Bill c d stop.val ∧ (d.reads.val ≤ d.allowance.val → r = tally ms) := by
  choose see rule using fun k => shows aligned known table k n
  obtain ⟨v,ok⟩ := index.levels i a read
  obtain ⟨stop,xs,ms,scan,declared,perm⟩ := candidates index.provided read ok rule
  obtain ⟨r,d,run,bill,eq⟩ := countOffers (j := 0#usize) (i := i) (stop := stop)
    aligned table rule xs (by simp [scan.size]) (by
      intro k h o atH hit
      simp at atH
      subst h
      exact scan.get k (by rw [scan.size];exact List.getElem?_eq_some_iff.mp hit |>.choose) o hit)
    none c
  refine ⟨stop,ms,r,d,scan.width,scan.bound,declared,?_,scan.size.symm ▸ bill,?_⟩
  · rw [opens.Facts.count,scan.width,bind_ok]
    exact run
  · intro paid
    exact (eq paid).trans (reorder perm)

end RustM4.Lookup
