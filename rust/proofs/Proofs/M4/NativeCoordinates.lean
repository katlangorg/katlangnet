import Proofs.M4.NativePosition

/-! Read back either side of the native parameter relation by position.
There is no choice of a second pre-registration vector with different
names, modes or coordinates. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

variable {id : graph.Patterns} {j : Nat} {xs ys : List graph.Pattern}

theorem Positioned.count (ps : Positioned id j xs ys) : ys.length = xs.length := by
  induction ps with
  | empty => rfl
  | next _ ih => simp [ih]

theorem Positioned.input (ps : Positioned id j xs ys) {zs}
    (other : Positioned id j zs ys) : xs = zs := by
  induction ps generalizing zs with
  | empty =>
    cases other
    rfl
  | @next i _ _ _ _ _ ih =>
    generalize i.val = start at other
    cases other with
    | next rest => rw [ih rest]

theorem Positioned.read (ps : Positioned id j xs ys) {k : Nat} {stored : graph.Pattern}
    (found : ys[k]? = some stored) :
    ∃ (i : Usize) (n : graph.Name) (mode : graph.Mode), i.val = j + k ∧
      xs[k]? = some ⟨.Bind ⟨.New,none,n,mode,none,false,0#usize⟩,none,none⟩ ∧
      stored = ⟨.Bind ⟨.Formal id i,none,n,mode,none,false,0#usize⟩,none,none⟩ := by
  induction ps generalizing k with
  | empty => simp at found
  | @next i n mode _ _ _ ih =>
    cases k with
    | zero =>
      cases Option.some.inj found
      exact ⟨i,n,mode,rfl,rfl,rfl⟩
    | succ k =>
      obtain ⟨l,m,t,pos,fromInput,shape⟩ := ih (k := k) found
      exact ⟨l,m,t,by omega,fromInput,shape⟩

theorem Positioned.record {k : Nat} {r : graph.Record} {n : graph.Name} {mode : graph.Mode}
    (ps : Positioned id j xs ys)
    (found : ys[k]? = some ⟨.Bind ⟨r,none,n,mode,none,false,0#usize⟩,none,none⟩) :
    ∃ i : Usize, i.val = j + k ∧ r = .Formal id i ∧
      xs[k]? = some ⟨.Bind ⟨.New,none,n,mode,none,false,0#usize⟩,none,none⟩ := by
  obtain ⟨i,u,v,pos,prior,eq⟩ := ps.read found
  cases eq
  exact ⟨i,pos,rfl,prior⟩

end RustM4.SourceImage
