import Proofs.M4.SourceScheduledResolutionOrder

/-! The marks above a reading order fit into the two counters. A reading order
lists the expressions of one level and, once more, the stored fallbacks of its
dots. On a 64 bit target the size of a level is enough for this. A 32 bit
target asks that few dots of a level share one fallback. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel Ownership SourceScheduledTables SourceScheduledSettlement
open SourceAdmission.SourceBranches SourceImage SourceReachedSettlement.Marks

variable {g : graph.Graph} {s : scope.Scopes}

/-- At most six dots of an ordered level share one stored fallback. -/
def Shared (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l → ∀ x,
    (l.occurrences.val.filterMap (callee g)).count x ≤ 6

/-- What the known marks pay for one name. -/
private def share (known : List (Nat × Nat)) (n : Nat) : Nat :=
  ((known.filter fun y => y.1 = n).map Prod.snd).sum

private theorem one_share (y : Nat × Nat) {ns : List graph.Node} {k : Nat}
    (often : ∀ x, ns.count x ≤ k) :
    (ns.map fun n => if y.1 = n.val then y.2 else 0).sum ≤ k*y.2 := by
  have all : ∀ ms : List graph.Node, (ms.map fun n => if y.1 = n.val then y.2 else 0).sum =
      ms.countP (fun n => y.1 = n.val) * y.2 := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih =>
      rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
      by_cases same : y.1 = m.val <;> simp [same]
      ring
  rw [all]
  refine Nat.mul_le_mul_right _ ?_
  by_cases some : ∃ n ∈ ns, y.1 = n.val
  · obtain ⟨n,_,same⟩ := some
    refine le_trans (le_of_eq ?_) (often n)
    refine List.countP_congr fun m _ => ?_
    simp only [decide_eq_true_eq,beq_iff_eq,same]
    exact ⟨fun h => (UScalar.eq_of_val_eq h).symm,fun h => by rw [h]⟩
  · rw [List.countP_eq_zero.mpr (fun n hit same => some ⟨n,hit,by simpa using same⟩)]
    exact Nat.zero_le _

private theorem shares (known : List (Nat × Nat)) {ns : List graph.Node} {k : Nat}
    (often : ∀ x, ns.count x ≤ k) :
    (ns.map fun n => share known n.val).sum ≤ k*(known.map Prod.snd).sum := by
  induction known with
  | nil => simp [share]
  | cons y known ih =>
    have split : (fun n : graph.Node => share (y :: known) n.val) =
        fun n => (if y.1 = n.val then y.2 else 0) + share known n.val := by
      funext n
      unfold share
      by_cases same : y.1 = n.val <;> simp [same]
    rw [split,List.sum_map_add,List.map_cons,List.sum_cons,Nat.mul_add]
    have := one_share y often
    omega

/-- The marks above every expression, bounded by what was paid for its name. -/
private theorem picked {n : Nat} (ledger : Ledger g n) (kept : Recorded g s) :
    ∃ known : List (Nat × Nat), (known.map Prod.snd).sum ≤ n ∧ ∃ left right : graph.Node → Nat,
      (∀ m, Marked g s m (left m) (right m)) ∧ ∀ m, left m + right m ≤ share known m.val := by
  obtain ⟨plain,known,all,sum⟩ := ledger
  have operand : ∀ {n m : graph.Node} {r e x l q}, s.sites.val[n.val]? = some (some r) →
      r.parent = some m → g.nodes.val[m.val]? = some e → e.term = .Grace x l q → n = x := by
    intro n m r e x l q read above stored mark
    obtain ⟨e',xs,pos,again,order,hit⟩ := kept.edge n r read m above
    cases Option.some.inj (stored.symm.trans again)
    rw [mark] at order
    cases Option.some.inj order
    have same := congrArg Prod.fst (List.mem_singleton.mp hit)
    cases pos <;> exact same
  have pick : ∀ n : graph.Node, ∃ a b, Marked g s n a b ∧ a + b ≤ share known n.val := by
    intro n
    by_cases held : ∃ r m e x l q, s.sites.val[n.val]? = some (some r) ∧ r.parent = some m ∧
        g.nodes.val[m.val]? = some e ∧ e.term = .Grace x l q
    · obtain ⟨r,m,e,x,l,q,read,above,stored,mark⟩ := held
      refine ⟨l.val + 0,q.val + 0,.next read above stored mark (.ends fun r' m' e' read' above'
        stored' x' l' q' mark' => ?_),?_⟩
      · obtain ⟨c,k,atX,bare⟩ := plain e' (List.mem_of_getElem? stored') x' l' q' mark'
        rw [← operand read' above' stored' mark',stored] at atX
        cases Option.some.inj atX
        rw [mark] at bare
        cases bare
      have entry := all e (List.mem_of_getElem? stored) x l q mark
      rw [← operand read above stored mark] at entry
      unfold share
      exact List.single_le_sum (by simp) _
        (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨entry,by simp⟩,rfl⟩)
    exact ⟨0,0,.ends fun r m e read above stored x l q mark =>
      held ⟨r,m,e,x,l,q,read,above,stored,mark⟩,Nat.zero_le _⟩
  choose left right marked bound using pick
  exact ⟨known,sum,left,right,marked,bound⟩

private theorem listed_sum {ns us : List graph.Node} (list : Listing g ns us)
    (w : graph.Node → Nat) :
    (us.map w).sum ≤ (ns.map w).sum + ((ns.filterMap (callee g)).map w).sum := by
  rw [← List.sum_append,← List.map_append]
  have sub : us.Subperm (ns ++ ns.filterMap (callee g)) :=
    List.subperm_ext_iff.mpr fun x _ => by rw [List.count_append]; exact list.often x
  obtain ⟨vs,perm,part⟩ := sub
  rw [← (perm.map w).sum_eq]
  exact (part.map w).sum_le_sum fun _ _ => Nat.zero_le _

/-- The marks of every admitted opening fit, on a 32 bit target only when few
dots of a level share a fallback. -/
theorem fitting (ledger : Ledger g 538968064) (kept : Recorded g s)
    (spans : ∀ i ∈ s.order.val, span s i ≤ 4194304)
    (narrow : Usize.max = 4294967295 → Shared g s) : Fitting g s := by
  obtain ⟨known,sum,left,right,marked,bound⟩ := picked ledger kept
  refine ⟨left,right,marked,fun i hit l level us list => ?_⟩
  have once := shares known (k := 1) (fun x => List.nodup_iff_count_le_one.mp
    (kept.once l (List.mem_of_getElem? level)) x)
  have again : ((l.occurrences.val.filterMap (callee g)).map fun n => share known n.val).sum +
      538968064 ≤ Usize.max := by
    by_cases small : Usize.max = 4294967295
    · have := shares known (narrow small i hit l level)
      omega
    · have wide : 18446744073709551615 ≤ Usize.max := by
        have := System.Platform.numBits_eq
        simp only [Usize.max,Usize.numBits,UScalarTy.numBits] at small ⊢
        rcases this with eq | eq <;> simp [eq] at small ⊢
      have few : (l.occurrences.val.filterMap (callee g)).length ≤ 4194304 :=
        (List.length_filterMap_le _ _).trans (by
          have := spans i hit
          simpa only [span,level] using this)
      have := shares known (ns := l.occurrences.val.filterMap (callee g)) (k := 4194304)
        (fun x => List.count_le_length.trans few)
      omega
  have total := listed_sum list (fun n => share known n.val)
  have one : (us.map left).sum ≤ (us.map fun n => share known n.val).sum :=
    List.sum_le_sum fun n _ => (Nat.le_add_right _ _).trans (bound n)
  have two : (us.map right).sum ≤ (us.map fun n => share known n.val).sum :=
    List.sum_le_sum fun n _ => (Nat.le_add_left _ _).trans (bound n)
  constructor <;> omega

end RustM4.Configured.SourceScheduledResolution
