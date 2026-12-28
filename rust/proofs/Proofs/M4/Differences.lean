import Relations.M4.Differences
import Proofs.M4.Priority
import Proofs.M4.Index

/-! No direct comparison is cached for a pair of declaration identities.
Each occurrence is read with its own keys. The flags for a runtime target,
a block and a pending region are deliberately not alias kind. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : admission.written.Shapes}

theorem readAt {k n id : Usize} (aligned : Ownership.Aligned s.table)
    (read : Class s k n id) : admission.written.Shapes.at s k n = .ok id := by
  obtain ⟨answer,get,order⟩ := Ownership.indexed aligned k n
  rw [admission.written.Shapes.at,get,bind_ok,(order id).mpr read]

theorem declared {n id} (ok : Ownership.Aligned s.table) (h : Class s 3#usize n id) :
    admission.written.Shapes.members s n = .ok id := readAt ok h

theorem rows {n id} (ok : Ownership.Aligned s.table) (h : Class s 1#usize n id) :
    admission.written.Shapes.rows s n = .ok id := readAt ok h

theorem parameters {n id} (ok : Ownership.Aligned s.table) (h : Class s 2#usize n id) :
    admission.written.Shapes.list s n = .ok id := readAt ok h

theorem branches {n id} (ok : Ownership.Aligned s.table) (h : Class s 4#usize n id) :
    admission.written.Shapes.branches s n = .ok id := readAt ok h

theorem node {n id} (ok : Ownership.Aligned s.table) (h : Class s 0#usize n id) :
    admission.written.Shapes.node s n = .ok id := readAt ok h

private theorem fromFields {a b : graph.Algorithm} {i j : graph.Instance}
    {x y : Usize} {u v : Usize} {first last : Form} (ok : Ownership.Aligned s.table)
    (get : graph.Graph.body g i = .ok a) (read : graph.Graph.body g j = .ok b)
    (p : Class s 3#usize i x) (q : Class s 3#usize j y)
    (l : Class s 1#usize a.opens u) (r : Class s 1#usize b.opens v)
    (one : Reading s i a first) (two : Reading s j b last) :
    admission.declarations.difference g s i j = .ok
      (difference ⟨i,a.identity,x,u,first⟩ ⟨j,b.identity,y,v,last⟩) := by
  have eq {a b : Usize} : a = b ↔ a.val = b.val := ⟨fun h => congrArg (·.val) h, UScalar.eq_of_val_eq⟩
  have okIf (c : Prop) [Decidable c] (v w : Option admission.Field) :
      Result.ok (if c then v else w) = if c then Result.ok v else Result.ok w := by split <;> rfl
  have p₁ := declared ok p
  have p₂ := declared ok q
  have o₁ := rows ok l
  have o₂ := rows ok r
  rw [admission.declarations.difference,get,bind_ok,read,bind_ok]
  cases one with
  | user kind params output =>
    cases two with
    | user k args body =>
      have params₁ := parameters ok params
      have params₂ := parameters ok args
      have out₁ := rows ok output
      have out₂ := rows ok body
      rcases kind with h|h|h <;> rcases k with e|e|e <;>
        simp [h,e,admission.declarations.user,p₁,p₂,o₁,o₂,params₁,params₂,out₁,out₂,
          bne_iff_ne,difference,bodyDifference] <;> simp only [okIf]
    | family k _ | link k _ =>
      rcases kind with h|h|h <;>
        simp [h,k,admission.declarations.user,p₁,p₂,o₁,o₂,bne_iff_ne,difference,bodyDifference] <;> simp only [okIf]
  | family kind arms =>
    cases two with
    | family k more =>
      simp [kind,k,admission.declarations.user,p₁,p₂,o₁,o₂,branches ok arms,branches ok more,
        bne_iff_ne,difference,bodyDifference]
      simp only [okIf,eq]
    | link k _ =>
      simp [kind,k,admission.declarations.user,p₁,p₂,o₁,o₂,bne_iff_ne,difference,bodyDifference]
      simp only [okIf]
    | user k _ _ =>
      rcases k with h|h|h <;>
        simp [kind,h,admission.declarations.user,p₁,p₂,o₁,o₂,bne_iff_ne,difference,bodyDifference] <;> simp only [okIf]
  | link kind target =>
    cases two with
    | link k other =>
      simp [kind,k,p₁,p₂,o₁,o₂,node ok target,node ok other,bne_iff_ne,difference]
      simp only [okIf]
    | family k _ =>
      simp [kind,k,admission.declarations.user,p₁,p₂,o₁,o₂,bne_iff_ne,difference,bodyDifference]
      simp only [okIf]
    | user k _ _ =>
      rcases k with h|h|h <;>
        simp [kind,h,admission.declarations.user,p₁,p₂,o₁,o₂,bne_iff_ne,difference,bodyDifference] <;> simp only [okIf]


theorem compare {i j a b} (ok : Ownership.Aligned s.table)
    (first : Stored g s i a) (second : Stored g s j b) :
    admission.declarations.difference g s i j = .ok (difference a b) := by
  rcases a with ⟨i',n,x,u,f⟩
  rcases b with ⟨j',m,y,v,k⟩
  obtain ⟨rfl,a,read,rfl,p,l,one⟩ := first
  obtain ⟨rfl,b,get,rfl,q,r,two⟩ := second
  exact fromFields ok ((Admit.body_iff _ _ _).mpr read) ((Admit.body_iff _ _ _).mpr get)
    p q l r one two

end RustM4.Written
