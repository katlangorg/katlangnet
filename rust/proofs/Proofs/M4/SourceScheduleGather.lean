import Proofs.M4.SourceSchedulePlaces
import Proofs.M4.SourceScheduleSeed
import Proofs.M4.SourceRegionGatherUnion

/-! Termination of the two physical scans of a part. The set of
joined places grows by at most one per child position, including
repeated places and unvisited children. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph Ownership HostRules HostRules.Regions
open SourceAdmission.SourceRegionGather (next_arc)

variable {g : graph.Graph} {s : Order} {r : Store} {p : Part} {m : Meter}
    {xs es : List Arc} {u : Group} {t : scope.Index Unit} {i : Usize}

theorem gather_rows (store : Places r) (members : Aligned s.members)
    (read : Children g true p xs) (bound : xs.length ≤ Usize.max)
    (tail : xs.drop i.val = es) (aligned : Aligned t) (cap : t.entries.val.length ≤ i.val)
    (before : Funded g u m) :
    ∃ w v, admission.regions.Regions.union_loop r g s p m u t i = .ok (w,v) ∧ Funded g v w := by
  induction es generalizing i m u t with
  | nil =>
    have last : xs[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    refine ⟨m,u,?_,before⟩
    rw [admission.regions.Regions.union_loop,child read,last,bind_ok]
  | cons e es ih =>
    obtain ⟨get,rest⟩ := next_arc bound tail
    obtain ⟨incVal,_,lt⟩ := further get bound
    obtain ⟨k,ns,edge⟩ := store.read e.part
    obtain ⟨fresh,z,put,held,more,_⟩ := put_name aligned k (by omega)
    have room : z.entries.val.length ≤ (inc i).val := by omega
    rw [admission.regions.Regions.union_loop,child read,get,bind_ok]
    cases fresh
    · obtain ⟨w,v,step,final⟩ := ih rest held room before
      exact ⟨w,v,by simpa [edge.place store.ok,put,lift,inc] using step,final⟩
    obtain ⟨names,atSlot,_⟩ := edge.names store.ok
    obtain ⟨a,b,add,paid⟩ := Collection.join members before names
    obtain ⟨w,v,step,final⟩ := ih rest held room paid
    refine ⟨w,v,?_,final⟩
    simp [edge.place store.ok,put,atSlot,add,lift]
    exact step

theorem gather_places (store : Places r) (read : Children g true p xs)
    (bound : xs.length ≤ Usize.max) (tail : xs.drop i.val = es)
    {k : Usize} (valid : k.val < r.lists.val.length) (b : Bool) :
    ∃ j many, admission.regions.Regions.below_loop r g p k b i = .ok (j,many) ∧
      j.val < r.lists.val.length := by
  induction es generalizing i k b with
  | nil =>
    have last : xs[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    refine ⟨k,b,?_,valid⟩
    rw [admission.regions.Regions.below_loop,child read,last,bind_ok]
  | cons e es ih =>
    obtain ⟨get,rest⟩ := next_arc bound tail
    obtain ⟨j,ns,edge⟩ := store.read e.part
    rw [admission.regions.Regions.below_loop,child read,get,bind_ok]
    simp only [edge.place store.ok,bind_ok]
    by_cases zero : k = 0#usize
    · obtain ⟨_,slot,_⟩ := edge.2
      simpa [zero,lift,inc] using ih rest (List.getElem?_eq_some_iff.mp slot).choose b
    by_cases empty : j = 0#usize
    · simpa [zero,empty,lift,inc] using ih rest valid b
    by_cases same : j = k
    · simpa [zero,same,lift,inc] using ih rest valid b
    simpa [zero,empty,same,lift,inc] using ih rest valid true

end RustM4.Configured.Schedule.Collection
