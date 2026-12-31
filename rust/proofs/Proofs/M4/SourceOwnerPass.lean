import Proofs.M4.SourceDeclarationPass
import Proofs.M4.Owners

/-! Generated records of different raw scopes occupy disjoint
intervals. A client can request evidence in source reachability
order, independent of the order in which the owners were lowered. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering RustM2

/-- Index the extra records by raw position in the remaining scope
list. No injectivity of source names or declarations is required. -/
structure Batches (r : lower.Region) (tree : raw.Tree) (g h : graph.Graph) (first : Nat)
    (xs : List raw.Scope) (jobs : Nat → List Record) : Prop where
  extra : ∀ i, NewJobs g h ((jobs i).map Record.head)
  apart : ∀ i j, i ≠ j →
    ((jobs i).map Record.head).Disjoint ((jobs j).map Record.head)
  member : ∀ n s, xs[n]? = some s → ∀ i : graph.Instance, i.val = first + n →
    ∀ a, h.bodies.val[i.val]? = some a →
      Emits r h (declared tree s.declarations.val) a.properties.val (jobs n)

variable {r : lower.Region} {t : Slice U16} {tree : raw.Tree} {cut left first : Nat}
  {g u h : graph.Graph} {xs : List raw.Scope} {s : raw.Scope} {jobs : Nat → List Record}

private def front (rs : List Record) (jobs : Nat → List Record) : Nat → List Record
  | 0 => rs
  | Nat.succ n => jobs n

private theorem Batches.cons {rs : List Record}
    (tail : Batches r tree u h (first+1) xs jobs)
    (added : NewJobs g u (rs.map Record.head))
    (p : Retains g u) (q : Retains u h)
    (owner : ∀ i : graph.Instance, i.val = first → ∀ a, h.bodies.val[i.val]? = some a →
      Emits r h (declared tree s.declarations.val) a.properties.val rs) :
    Batches r tree g h first (s::xs) (front rs jobs) := by
  have off (n : Nat) : (rs.map Record.head).Disjoint ((jobs n).map Record.head) := by
    intro a i j
    exact (added.2 a i).2 ((tail.extra n).2 a j).1
  constructor
  · intro n
    cases n with
    | zero =>
      exact ⟨added.1,fun j hit => ⟨(added.2 j hit).1,fun high =>
        (added.2 j hit).2 (earlier q high)⟩⟩
    | succ n =>
      have next := tail.extra n
      exact ⟨next.1,fun j hit => ⟨earlier p (next.2 j hit).1,(next.2 j hit).2⟩⟩
  · intro i j ne
    cases i <;> cases j
    · contradiction
    · exact off _
    · exact (off _).symm
    · exact tail.apart _ _ (by omega)
  · intro n b get i eq
    cases n with
    | zero =>
      cases Option.some.inj get
      exact owner i eq
    | succ n => exact tail.member n b get i (by omega)

theorem owner_pass {it : Cursor raw.Scope}
    (tail : Rest it.iter xs)
    (valid : ∀ s ∈ xs, ∀ p ∈ s.declarations.val, ValidMember r t tree cut p)
    (within : r.bodies.val + it.count.val + xs.length ≤ cut)
    (bound : cut ≤ g.bodies.val.length) (start : Prepared g (total tree xs + left))
    (blank : Blank g (r.bodies.val+it.count.val) xs.length)
    (fresh : Fresh g (touched r tree xs)) (disjoint : (touched r tree xs).Nodup)
    (empty : Ownership.containsRows g 0#usize [])
    (call : declareAt r t tree it g = .ok h) :
    Later cut g h ∧ Before g h (r.bodies.val+it.count.val) ∧
      ∃ jobs, Batches r tree g h (r.bodies.val+it.count.val) xs jobs := by
  induction xs generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last tail,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨.refl _ _,fun _ _ _ get => ⟨_,get,rfl⟩,fun _ => [],
      by constructor <;> simp [NewJobs]⟩
  | cons s xs ih =>
    have limit := bound.trans g.bodies.property
    obtain ⟨k,read,rest,cursor⟩ := RustM4.advance (it := it) tail (by omega)
    rw [List.length_cons] at within blank
    have load : total tree (s::xs) = demand tree s.declarations.val + total tree xs := by simp [total]
    have split' : touched r tree (s::xs) =
        edits r tree s.declarations.val ++ touched r tree xs := by simp [touched]
    rw [load,Nat.add_assoc] at start
    rw [split'] at fresh disjoint
    obtain ⟨i,get,edge⟩ := body_at r it.count (by unfold Room;omega)
    unfold Edge at edge
    rw [←edge] at blank
    have clear := blank i le_rfl (by omega)
    obtain ⟨a,_,step,_⟩ := ownerList (valid s (by simp)) bound start
      (owner := i) clear fresh.split.1 (List.nodup_append.mp disjoint).1
    have one : lower.Region.members_loop ⟨alloc.vec.Vec.deref s.declarations,0⟩ r i t tree g =
        .ok a := by simpa only [lower.Region.members,core.slice.Slice.iter,bind_ok] using step
    obtain ⟨ms,added,pass⟩ := declarations (owner := i) (iterates s.declarations)
      (valid s (by simp)) empty (by omega) bound start fresh.split.1
      (List.nodup_append.mp disjoint).1 one
    have free := fresh.remaining added.steady disjoint
    have remain := untouchedTail added.order blank
    have next : r.bodies.val + k.count.val = i.val + 1 := by omega
    rw [←next] at remain
    have after : declareAt r t tree k a = .ok h := by
      unfold declareAt at call ⊢
      rw [lower.append_loop5,read,bind_ok] at call
      simpa [get,step] using call
    obtain ⟨post,before,others,batches⟩ :=
      ih rest (fun _ m => valid _ (List.mem_cons_of_mem _ m)) (by omega)
        (bound.trans added.grows.length) added.after remain free (List.nodup_append.mp disjoint).2.1
        (carries_zero empty added.grows) after
    rw [next] at before batches
    obtain ⟨rs,emit,extra⟩ := pass.emit _ post
    rw [←edge]
    refine ⟨pass.later.trans post,preserveBefore added.order before,front rs others,
      batches.cons extra added.grows post.grow ?_⟩
    intro j eq b found
    have same : j = i := UScalar.eq_of_val_eq eq
    subst j
    obtain ⟨v,atV,nil⟩ := clear
    obtain ⟨w,atW,write⟩ := added.order i v atV
    obtain ⟨z,atZ,kept⟩ := before i (by omega) w atW
    have sameBody := Option.some.inj (found.symm.trans atZ)
    subst b
    rw [kept,write,ite_eq_left rfl,nil,List.nil_append]
    exact emit

end RustM4.SourceAdmission.SourceBranches.Expansion
