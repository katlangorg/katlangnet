import Relations.M4.Directory
import Proofs.M4.BinderIndex
import Proofs.Write

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {id : graph.Patterns}
variable {t u : scope.Index scope.Binding} {ps : List graph.Pattern}

theorem unique_names {xs ys : List graph.Pattern} (p : NamesAt g id xs) (q : NamesAt g id ys) :
    xs = ys := by
  obtain ⟨v,left,a⟩ := p
  obtain ⟨w,right,b⟩ := q
  cases Option.some.inj (left.symm.trans right)
  exact Patterns.Expansion.unique a b

theorem pick_else {α : Type} (xs : List (Usize × α)) {i j : Usize} (n : Usize)
    (other : j ≠ i) : pick i j n xs = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases p;simp [pick,other,ih]

theorem Extends.earlier (extendsAt : Extends t u id (ps.filterMap named)) {i : graph.Patterns}
    (other : i ≠ id) (n : graph.Name) (answer : Option scope.Binding)
    (prior : Exact t i n answer) : Exact u i n answer := by
  have yes := extendsAt i n answer prior
  rw [pick_else _ n other] at yes
  cases answer <;> exact yes

def flag (s : scope.Scopes) (id : graph.Patterns) : scope.Scopes :=
  {s with indexed := RustM3.write s.indexed id true}

theorem introduce (h : Directory g s) (fresh : s.indexed.val[id.val]? = some false)
    (head : NamesAt g id ps) (added : Extends s.captures t id (ps.filterMap named)) :
    Directory g {flag s id with captures := t} := by
  intro i
  have old := h i
  by_cases same : i = id
  · subst i
    have lt := (List.getElem?_eq_some_iff.mp fresh).choose
    simp [fresh] at old
    simp only [flag,RustM3.write_val,List.getElem?_set_self lt,ite_true]
    exact ⟨ps,head,fun n => added id n none (old n)⟩
  have ne : id.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq.symm)
  simp [flag,RustM3.write_val,ne]
  split at old
  · rename_i yes
    obtain ⟨_,read,known⟩ := old
    rw [ite_eq_left yes]
    exact ⟨_,read,fun n => added.earlier same _ _ (known n)⟩
  rename_i no
  rw [ite_eq_right no]
  exact fun n => added.earlier same _ _ (old n)

end RustM4.Ownership
