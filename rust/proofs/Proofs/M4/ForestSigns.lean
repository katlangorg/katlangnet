import Proofs.M4.ForestCore
import Proofs.M4.HostShape

/-! Binding registration changes the binder record. The child
addresses are therefore determined by the list before registration.
A flat signature appends no edge. A deconstruction uses two fresh
lists and appends exactly one edge between them. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel
open Ownership.HeadLists (children)
open Host.Shape (Alike)

variable {g h v : graph.Graph} {i j : graph.Patterns} {xs ys : alloc.vec.Vec graph.Pattern}

private theorem child {p q} (pair : Alike p q) : Patterns.child q = Patterns.child p := by
  unfold Alike at pair
  cases kind : p.kind <;> rw [kind] at pair
  case Bind =>
    obtain ⟨_,eq⟩ := pair
    simp [Patterns.child,eq,kind]
  all_goals
    dsimp only at pair
    simp only [Patterns.child,pair,kind]

private theorem alike {ps qs} (pairs : List.Forall₂ Alike ps qs) :
    children qs = children ps := by
  induction pairs with
  | nil => rfl
  | cons first _ ih =>
    unfold children at ih ⊢
    rw [List.filterMap_cons,List.filterMap_cons,child first,ih]

theorem signed (call : graph.Graph.signature g xs = .ok (i,h)) :
    h.bodies = g.bodies ∧ i.val = g.patterns.val.length ∧
    h.patterns.val.length = g.patterns.val.length + 1 ∧
    edges h = edges g ++ children xs.val := by
  obtain ⟨v,equal,position,more,pairs⟩ := Host.Shape.signed call
  exact ⟨by rw [equal],position,by simp [more],by simp [edges,more,alike pairs]⟩

theorem flat (ok : Wiring.Vector 0 xs) : children xs.val = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hit
  obtain ⟨p,mem,here⟩ := List.mem_filterMap.mp hit
  obtain ⟨j,child,rfl⟩ := Option.map_eq_some_iff.mp here
  have limit := ok p mem
  cases kind : p.kind <;> simp [Patterns.child,Wiring.EdgeAt,kind] at child limit

private theorem grown {added : List Nat} (same : h.bodies = g.bodies)
    (size : g.patterns.val.length ≤ h.patterns.val.length)
    (append : edges h = edges g ++ added) (once : added.Nodup)
    (new : ∀ k ∈ added, g.patterns.val.length ≤ k ∧ k < h.patterns.val.length) :
    Step g h := by
  have carry : ∀ {k}, Clear g k → Clear h k := by
    intro k prior
    refine ⟨prior.1.trans_le size,?_⟩
    rw [append,List.mem_append]
    exact fun hit => hit.elim prior.2 fun mem => (Nat.not_le.mpr prior.1) (new k mem).1
  refine ⟨fun _ => carry,fun ok => ⟨carry ok.blank,?_,?_,?_⟩⟩
  · rw [append,List.nodup_append]
    exact ⟨ok.unique,once,fun _ a _ b eq => (Nat.not_le.mpr (ok.bounded _ a)) (eq.symm ▸ (new _ b).1)⟩
  · intro k hit
    rw [append,List.mem_append] at hit
    exact hit.elim (fun p => (ok.bounded _ p).trans_le size) fun p => (new _ p).2
  intro a hit
  rw [same] at hit
  have before := ok.stored _ hit
  exact ⟨carry before.head,fun b seen => carry (before.arms b seen)⟩

theorem Step.signature (call : graph.Graph.signature g xs = .ok (i,h))
    (ok : Wiring.Vector 0 xs) (safe : Safe g) : Step g h ∧ Clear h i.val := by
  obtain ⟨bs,pos,len,more⟩ := signed call
  rw [flat ok] at more
  refine ⟨grown bs (by omega) more (by simp) (by simp),by rw [pos,len]; omega,?_⟩
  rw [more,List.append_nil,pos]
  exact fun hit => (Nat.lt_irrefl _) (safe.bounded _ hit)

theorem Step.pair (first : graph.Graph.signature g xs = .ok (i,h))
    (ok : Wiring.Vector 0 xs) (child : children ys.val = [i.val])
    (second : graph.Graph.signature h ys = .ok (j,v)) (safe : Safe g) :
    Step g v ∧ Clear v j.val := by
  obtain ⟨bs,pos,len,more⟩ := signed first
  obtain ⟨bs',pos',len',more'⟩ := signed second
  rw [more,flat ok,List.append_nil,child] at more'
  refine ⟨grown (bs'.trans bs) (by omega) more' (by simp) ?_,by omega,?_⟩
  · intro k mem
    cases List.mem_singleton.mp mem
    omega
  rw [more',List.mem_append,List.mem_singleton]
  rintro (old|eq)
  · have := safe.bounded _ old
    omega
  omega

end RustM4.Configured.Absent.Forest
