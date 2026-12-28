import Proofs.M4.CompletedIndex

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s t : scope.Scopes} {i : graph.Instance} {a : graph.Algorithm}
variable {l : scope.Level} {ids : List graph.Instance}

theorem completed (aligned : Aligned t.captures)
    (arms : AllArms s) (updated : Updated g s t ids)
    (level : s.levels.val[i.val]? = some l) (stored : g.bodies.val[i.val]? = some a)
    (here : i ∈ ids) :
    ∃ ps, NamesAt g (chosenHead l a) ps ∧ ∀ n, scope.Scopes.completed t g i n =
      .ok (pick (chosenHead l a) (chosenHead l a) n (ps.filterMap named)) := by
  have known : t.indexed.val[(chosenHead l a).val]? = some true := by
    have usual := updated.index.current i a here stored
    cases how : l.ingress with
    | none => simpa [chosenHead,how] using usual
    | some tag =>
      cases tag <;> simp only [chosenHead,how] <;> try exact usual
      exact updated.index.original _ (arms i l level _ _ how)
  have read : scope.Scopes.level t i = .ok l := by
    have bound := (List.getElem?_eq_some_iff.mp level).choose
    simp [scope.Scopes.level,fetch,updated.levels,List.getElem?_append_left bound,level]
  have recorded := updated.index.directory (chosenHead l a)
  rw [ite_eq_left known] at recorded
  obtain ⟨ps,expand,exactly⟩ := recorded
  refine ⟨ps,expand,fun n => ?_⟩
  have get := searchable aligned _ _ _ (exactly n)
  have body := (Admit.body_iff g _ _).mpr stored
  have use (id : graph.Patterns) (answer : Option scope.Binding)
      (h : scope.Index.get t.captures id n = .ok answer) :
      (do let o ← scope.Index.get t.captures id n
          match o with
          | none => Result.ok none
          | some _ => Result.ok o) = .ok answer := by cases answer <;> simp [h]
  have done := use _ _ get
  cases how : l.ingress with
  | none => simpa [scope.Scopes.completed,read,how,body,chosenHead] using! done
  | some tag =>
    cases tag <;> simpa [scope.Scopes.completed,read,how,body,chosenHead] using! done

end RustM4.Ownership
