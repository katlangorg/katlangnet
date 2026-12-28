import Relations.M4.PublicationOrder
import Proofs.M4.Settle
import Proofs.M4.Sort

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {d : Network} {xs : Site} {f : Flow} {l : Levels}
variable {p : graph.Property} {v : Published} {ns : List Need} {site : graph.Instance}

private theorem unique {x : Path} (nd : ns.Nodup) : (ns.filterMap (locate x)).Nodup := by
  induction ns with
  | nil => simp
  | cons n rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases atN : distance n.owner x with
    | none => simpa [List.filterMap_cons,locate,atN] using ih tail
    | some k =>
      have hit : locate x n = some (n,k) := by simp [locate,atN]
      rw [List.filterMap_cons,hit]
      refine List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro found
      obtain ⟨q,mem,look⟩ := List.mem_filterMap.mp found
      cases eq : distance q.owner x <;> simp [locate,eq] at look
      exact fresh (look.1 ▸ mem)

theorem classified {ys} (current : Frontier d f ys) (fixed : Fixed d f)
    (positions : Positions g d.paths f p v) : Classified d p v := by
  obtain ⟨rs,eq,ordered⟩ := positions
  have perm := ordered.perm.map view
  rw [eq] at perm
  have seen : ∀ n, n ∈ inputs f p ↔ Reaches d p.body n := by
    intro n
    rw [←fixed]
    cases hit : f.sets.val[p.body.val]? <;> simp [inputs,Holds,hit]
  have distinct : (inputs f p).Nodup := by
    unfold inputs
    cases hit : f.sets.val[p.body.val]? with
    | none => simp
    | some q => exact (current.counts _ _ hit).1
  refine ⟨perm.nodup_iff.mpr (unique distinct),?_⟩
  intro n k
  rw [perm.mem_iff,List.mem_filterMap]
  constructor
  · rintro ⟨a,mem,lookup⟩
    cases atA : distance a.owner (d.paths p.owner) <;> simp [locate,atA] at lookup
    obtain ⟨rfl,rfl⟩ := lookup
    exact ⟨(seen _).mp mem,atA⟩
  rintro ⟨reach,loc⟩
  exact ⟨n,(seen n).mpr reach,by simp [locate,loc]⟩

theorem position_loop {it : Iter Need} {path : Path} (ready : Valid l (some site) path)
    (tail : Rest it ns) (space : v.val.length + ns.length ≤ Usize.max) :
    ∃ z, exposure.settle.required_loop it l site v = .ok z ∧
      z.val.map view = v.val.map view ++ ns.filterMap (locate path) := by
  induction ns generalizing it v with
  | nil =>
    rw [exposure.settle.required_loop,exhausted tail]
    simp
  | cons n ns ih =>
    obtain ⟨j,get,rest⟩ := more tail
    obtain ⟨d,run,eq⟩ := depth ready n.owner
    simp only [List.length_cons] at space
    rw [exposure.settle.required_loop,get,bind_ok]
    simp [run]
    cases d with
    | none =>
      obtain ⟨z,done,mapped⟩ := ih (v := v) rest (by omega)
      have hit : locate path n = none := by simp [locate,←eq]
      exact ⟨z,done,by simp [hit,mapped]⟩
    | some k =>
      obtain ⟨w,push,add⟩ := RustM2.push v (⟨n.name,n.owner,k⟩ : Requirement) (by omega)
      obtain ⟨z,done,mapped⟩ := ih (v := w) rest (by simp [add];omega)
      have hit : locate path n = some (n,k.val) := by simp [locate,←eq]
      exact ⟨z,by simp [push,done],by simp [hit,mapped,add,view]⟩

end RustM4.Access
