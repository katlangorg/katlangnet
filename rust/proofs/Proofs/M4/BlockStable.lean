import Proofs.M4.BlockGrowth

/-! Address conservation through an individual tree change.
Comparisons use permutations because publication follows declaration
order, while nested callbacks complete in stack order. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

def queued (a : raw.Tree) (xs : List Action) := (slots a xs).flatMap (rows a)

theorem rearrange (a : raw.Tree) (xs : List Action) :
    (pool a xs).Perm (xs.flatMap future ++ queued a xs ++ claimed a) := by
  unfold pool
  apply List.Perm.append_right
  have eq : queued a xs = xs.flatMap (fun x => (reserved a x).flatMap (rows a)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [queued,slots_cons,List.flatMap_append,List.flatMap_cons]
      rw [←ih];rfl
  rw [eq]
  exact (List.flatMap_append_perm _ _ _).symm

theorem Growth.waiting_eq (grow : Growth a b) (ok : Sound a xs)
    (same : ∀ i ∈ slots a xs, rows b i = rows a i) :
    xs.flatMap (waiting b) = xs.flatMap (waiting a) := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih ok.tail
      (fun i m => same i (List.mem_append_right _ m))]
    rw [waiting,waiting,grow.reserved_eq ok (.head _)]
    suffices (reserved a h).flatMap (rows b) = (reserved a h).flatMap (rows a) by rw [this]
    rw [slots_cons] at same
    have eq : ∀ i ∈ reserved a h, rows b i = rows a i :=
      fun i m => same i (List.mem_append_left _ m)
    clear same
    generalize reserved a h = ks at eq ⊢
    induction ks with
    | nil => rfl
    | cons k ks prev =>
      rw [List.flatMap_cons,List.flatMap_cons,eq k (.head _),prev (fun i m => eq i (.tail _ m))]

structure Preserves (a b : raw.Tree) (xs : List Action) : Prop where
  sound : Sound a xs → Sound b xs
  free : Sound a xs → ∀ i, Free a xs i → Free b xs i
  nodes : ∀ (k : Nat) e, a.nodes.val[k]? = some e → b.nodes.val[k]? = some e

def Stable (a b : raw.Tree) := ∀ xs, Preserves a b xs

theorem Preserves.refl (a xs) : Preserves a a xs := ⟨id,fun _ _ h => h,fun _ _ h => h⟩

theorem Preserves.trans (ab : Preserves a b xs) (bc : Preserves b c xs) :
    Preserves a c xs :=
  ⟨bc.sound ∘ ab.sound,fun h j f => bc.free (ab.sound h) j (ab.free h j f),
   fun i e get => bc.nodes i e (ab.nodes i e get)⟩

theorem Preserves.last {last} (move : Preserves a b xs) (valid : Sound a xs)
    (value : Register a xs last) : Register b xs last :=
  fun _ h => (value _ h).move move.nodes (move.free valid)

theorem Growth.preserved (grow : Growth a b) (perm : (claimed b).Perm (claimed a))
    (rowsEq : Sound a xs → ∀ i ∈ slots a xs, b.bundles.val[i]? = a.bundles.val[i]?) :
    Preserves a b xs := by
  have same (ok : Sound a xs) : (pool b xs).Perm (pool a xs) := by
    have frozen := fun i mem => (grow.frozen (ok.stored i mem) (rowsEq ok i mem)).2
    rw [pool,pool,grow.waiting_eq ok frozen]
    exact perm.append_left _
  refine ⟨?_,?_,grow.nodes⟩
  · intro ok
    apply grow.finish ok (fun i m => (grow.frozen (ok.stored i m) (rowsEq ok i m)).1)
    · exact (same ok).nodup_iff.mpr ok.unique
    exact fun i m => (ok.inside i ((same ok).mem_iff.mp m)).trans_le grow.size
  exact fun ok i h => ⟨h.1.trans_le grow.size,fun mem => h.2 ((same ok).mem_iff.mp mem)⟩

theorem Stable.refl (a) : Stable a a := Preserves.refl a

theorem Stable.trans (ab : Stable a b) (bc : Stable b c) : Stable a c :=
  fun xs => (ab xs).trans (bc xs)

theorem Stable.same (bodies : b.bodies = a.bodies) (groups : b.groups = a.groups)
    (nodes : b.nodes = a.nodes) (bundles : b.bundles = a.bundles) : Stable a b := by
  intro xs
  apply Growth.preserved (Growth.same bodies (by rw [bundles]) (by rw [nodes];intros;assumption))
  · simp [claimed,Registry.allArms,properties,bodies,groups]
  intro _ _ _
  rw [bundles]

end RustM4.ParserRoom.Blocks
