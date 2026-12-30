import Proofs.M4.SourceRegionChildren

/-! Reduce correctness of the returned region table to a single
record step on a postorder prefix. The iteration is over the actual
declaration scan, with the original child lists at each step. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph HostRules
open HostRules.Regions

variable {g : graph.Graph} {r : Network} {i : graph.Node} {s : admission.order.Order}
    {t u : Store} {links : Aliases} {m w : Meter} {xs ys : List Part}

/-- Local obligation for a successful record on the actual prefix.
The source children can include parts without a row in the prefix.
Such children read the empty list and supply no inputs. -/
def RegionStep (g : graph.Graph) (r : Network) (i : graph.Node) (s : admission.order.Order) : Prop :=
  ∀ links, Tracks g links → ∀ p xs ys, s.after.val = xs ++ p::ys →
    OpenAt (selected g r) (.Expr i) p → p ∉ xs →
    (∀ e ∈ (selected g r).children p, e.part ∈ xs) →
    ∀ t u m w, Recorded g (selected g r) (.Expr i) t xs m →
      (∀ e ∈ r.children p, ∃ k ns, ReadsAt t e.part k ns ∧
        (∀ a ∈ ns, Used g (selected g r) (.Expr i) a) ∧
        (available g e.part = false → k = 0#usize ∧ ns = [])) →
      (∀ n, Input g (selected g r) t p n ↔ Input g r t p n) →
      admission.regions.Regions.record t g s links p m = .ok (u,w) →
      Recorded g (selected g r) (.Expr i) u (xs ++ [p]) w

private theorem rows (active : Active g i (selected g r))
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (step : RegionStep g r i s) (tracked : Tracks g links)
    (order : s.after.val = xs ++ ys) {it} (tail : Rest it ys)
    (before : Recorded g (selected g r) (.Expr i) t xs m)
    (call : admission.regions.Regions.new_loop it g s.before s.after s.duplicate s.members
      s.repeated s.heads s.active s.shared s.identities m t links = .ok (w,u)) :
    Recorded g (selected g r) (.Expr i) u s.after.val w := by
  obtain ⟨parts,tour,one,_⟩ := seq.visit
  have reached {p} (hit : p ∈ s.after.val) : OpenAt (selected g r) (.Expr i) p :=
    let mem := (seq.same parts tour).mem_iff.mpr hit
    ⟨Labels.included active tour mem,(tour.exact p).mp mem⟩
  have unique := (seq.same parts tour).nodup_iff.mp one
  induction ys generalizing it t m xs with
  | nil =>
    rw [admission.regions.Regions.new_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simpa only [order,List.append_nil] using before
  | cons p ys ih =>
    obtain ⟨_,get,rest⟩ := RustM2.more tail
    rw [admission.regions.Regions.new_loop,get,bind_ok] at call
    obtain ⟨⟨_,_⟩,add,call⟩ := returned call
    have earlier := next_part (order ▸ seq.post : Admit.Walk.Finishes (selected g r) (xs ++ p::ys))
    have fresh : p ∉ xs := by
      have disj := (List.nodup_append.mp (order ▸ unique : (xs ++ p::ys).Nodup)).2.2
      exact fun mem => disj p mem p List.mem_cons_self rfl
    have present : ∀ q ∈ xs, available g q = true := fun q h =>
      (List.mem_filter.mp (reached (show q ∈ s.after.val by simp [order,h])).1).2
    have next := step links tracked p xs ys order (reached (by simp [order])) fresh earlier
      _ _ _ _ before (region_children before.storage present earlier)
      (region_inputs before.storage present earlier) add
    exact ih (xs := xs ++ [p]) (by simpa using order) rest next call

theorem region_scan (active : Active g i (selected g r))
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (step : RegionStep g r i s)
    (call : admission.regions.Regions.new g s m = .ok (u,w)) :
    Recorded g (selected g r) (.Expr i) u s.after.val w := by
  obtain ⟨links,index,tracked⟩ := alias_names g
  obtain ⟨ix,make,ok,len,absent⟩ := Ownership.empty Usize
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new (alloc.vec.Vec graph.Name))
    (alloc.vec.Vec.new _) (by simp; have := RustM2.room; omega)
  have init : Recorded g (selected g r) (.Expr i) ⟨v,ix,alloc.vec.Vec.new _⟩ [] m :=
    ⟨⟨ok,by simp [len],by simp [eq],⟨alloc.vec.Vec.new _,by simp [eq],by simp⟩,
      by simp [Absent],by simp,fun _ _ => absent _ _⟩,by simp,by simp,by simp⟩
  simp only [admission.regions.Regions.new,make,push,index,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,iter,call⟩ := returned call
  have rest : Rest ⟨alloc.vec.Vec.deref s.after,0⟩ s.after.val := by simp [Rest]
  have recorded := rows active seq step tracked (by simp) rest init iter
  obtain ⟨_,screening,valid⟩ := screen recorded
  simp only [uncurry_apply_pair] at call
  cases Result.ok_injective (screening.symm.trans call)
  exact valid

theorem entry_regions (active : Active g i (selected g r))
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (step : RegionStep g r i s) {keep z}
    (entry : SourceMeter.Entered g s (.Expr i) keep z) :
    Storage g (selected g r) (.Expr i) z.regions s.after.val ∧
      ∀ p, Reached (selected g r) (.Expr i) p →
        ∀ n, Free z.regions p n ↔ External g (selected g r) n p := by
  obtain ⟨_,_,_,_,_,run,_⟩ := entry.build
  have valid := region_scan active seq step run
  obtain ⟨xs,tour,_⟩ := seq.visit
  refine ⟨valid.storage,fun p hit n => valid.exactly entry.live.clean ?_⟩
  exact (seq.same xs tour).mem_iff.mp ((tour.exact p).mpr hit)

end RustM4.SourceAdmission
