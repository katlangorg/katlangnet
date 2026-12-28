import Relations.M4.Captured
import Proofs.M4.Index
import Proofs.M4.Priority

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : scope.Scopes} {g : graph.Graph} {word : graph.Name}
variable {i : graph.Instance} {l : scope.Level} {a : graph.Algorithm}
variable {height : graph.Instance → Nat} {owner : Option graph.Instance}

theorem head_read (level : s.levels.val[i.val]? = some l) (stored : g.bodies.val[i.val]? = some a)
    {hit : Option scope.Binding}
    (read : scope.Index.get s.captures (binderHead l a) word = .ok hit) :
    scope.Scopes.completed s g i word = .ok hit := by
  have reached : scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,level]
  have yes := (Admit.body_iff g i a).mpr stored
  rw [scope.Scopes.completed,reached,bind_ok]
  cases entry : l.ingress with
  | none =>
    simp [binderHead,entry] at read
    cases hit <;> simp [yes,read]
  | some b =>
    cases b <;> simp [binderHead,entry] at read <;> cases hit <;> simp [yes,read]

theorem captured (indexedAt : Aligned s.captures)
    (space : s.levels.val.length ≤ g.bodies.val.length) (rank : Ownership.Ranked s height)
    (bound : i.val < s.levels.val.length) (word : graph.Name) :
    ∃ steps owner, Captured s g word (some i) steps owner ∧ steps ≤ height i + 1 := by
  generalize eq : height i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have here := List.getElem?_eq_getElem bound
    have body := List.getElem?_eq_getElem (bound.trans_le space)
    let l := s.levels.val[i.val]
    let a := g.bodies.val[i.val]
    obtain ⟨hit,_,exactly⟩ := indexed indexedAt (binderHead l a) word
    cases hit with
    | some x => exact ⟨1,some i,.found here body ((exactly x).mp rfl),by omega⟩
    | none =>
      have absent : ¬∃ x, Entry s.captures (binderHead l a) word x := by
        rintro ⟨x,hit⟩
        cases (exactly x).mpr hit
      cases parent : l.parent with
      | none =>
        refine ⟨1,none,.next here body absent ?_,by omega⟩
        change Captured s g word l.parent 0 none
        rw [parent]
        exact .miss
      | some p =>
        obtain ⟨lt,less⟩ := rank.link i l here p parent
        obtain ⟨steps,who,cert,limit⟩ := ih (height p) (by omega) lt rfl
        refine ⟨steps+1,who,.next here body absent ?_,by omega⟩
        change Captured s g word l.parent steps who
        rwa [parent]

end RustM4.Access
