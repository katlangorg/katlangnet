import Relations.M4.DottedRequests

/-! The ordinal descriptions determine a unique input to the host API.
Each sequence of successful construction calls determines its handles
and submitted state. -/

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

theorem Call.unique {s t u q j k} (a : Call s q j t) (b : Call s q k u) :
    j = k ∧ t = u := by
  cases a <;> cases b
  all_goals
    rename_i first second
    exact Prod.mk.inj (Result.ok_injective (first.symm.trans second))

theorem Calls.unique {qs ids js s t} (a : Calls qs ids s) (b : Calls qs js t) :
    ids = js ∧ s = t := by
  induction a generalizing js t with
  | start first =>
    generalize eq : ([] : List Request) = xs at b
    cases b with
    | start second => exact ⟨rfl,Result.ok_injective (first.symm.trans second)⟩
    | next => simp at eq
  | @next qs ids s q id v _ done ih =>
    generalize eq : qs ++ [q] = xs at b
    cases b with
    | start => simp at eq
    | next prev last =>
      obtain ⟨rfl,same⟩ := List.append_inj' eq rfl
      obtain rfl := List.cons.inj same |>.1
      obtain ⟨rfl,rfl⟩ := ih prev
      obtain ⟨rfl,rfl⟩ := done.unique last
      exact ⟨rfl,rfl⟩

namespace Dotted

private theorem lists {α β : Type} {r : α → β → Prop}
    (unique : ∀ {i a b}, r i a → r i b → a = b) {xs ys zs}
    (p : List.Forall₂ r xs ys) (q : List.Forall₂ r xs zs) : ys = zs := by
  induction p generalizing zs with
  | nil => cases q; rfl
  | cons h _ ih =>
    cases q with
    | cons h' tail => exact congrArg₂ List.cons (unique h h') (ih tail)

private theorem eqKey {i j : Usize} {n : Nat} (a : i.val = n) (b : j.val = n) : i = j :=
  UScalar.eq_of_val_eq (a.trans b.symm)

private theorem declaration {x a b} (one : row x a) (two : row x b) : a = b := by
  cases a
  cases b
  unfold row at one two
  obtain ⟨key,value,pub,acc,span⟩ := one
  obtain ⟨key',value',pub',acc',span'⟩ := two
  dsimp only at key key' value value' pub pub' acc acc' span span'
  rw [eqKey key key',eqKey value value',pub,pub',acc,acc',span,span']

private theorem algorithm {i xs} {a b : host.Algorithm}
    (one : scopeOf a i xs) (two : scopeOf b i xs) (body : a.body = b.body) : a = b := by
  obtain ⟨id,⟨parent,opens,ds⟩,kind⟩ := a
  obtain ⟨id',⟨parent',opens',ds'⟩,kind'⟩ := b
  obtain ⟨k,p,o,rowsA⟩ := one
  obtain ⟨k',p',o',rowsB⟩ := two
  have sameId : id = id' := eqKey k k'
  have sameOpen : opens = opens' := eqKey o o'
  have sameParent : parent = parent' := p.trans p'.symm
  have sameRows : ds = ds' := alloc.vec.Vec.ext _ _ (lists (r := row) declaration rowsA rowsB)
  change kind = kind' at body
  rw [sameId,sameOpen,sameParent,sameRows,body]

private theorem written {w a b} (one : matchesWrite w a) (two : matchesWrite w b) : a = b := by
  unfold matchesWrite at one two
  split at one <;> try contradiction
  all_goals split at two <;> try contradiction
  all_goals (rename_i same; cases same)
  · exact congrArg Request.word (Slice.ext _ _ (one.trans two.symm))
  · rfl
  · exact congrArg (fun i => Request.expression (.Read i) none) (eqKey one two)
  · obtain ⟨i,m,j⟩ := one
    obtain ⟨i',m',j'⟩ := two
    rw [eqKey i i',eqKey m m',eqKey j j']
  · exact congrArg Request.rows (alloc.vec.Vec.ext _ _ (one.trans two.symm))
  · obtain ⟨p,x,r,body⟩ := one
    obtain ⟨q,y,s,body'⟩ := two
    exact congrArg Request.algorithm (algorithm p q (by rw [body,body',eqKey r s]))
  · obtain ⟨p,x,r,body⟩ := one
    obtain ⟨q,y,s,body'⟩ := two
    exact congrArg Request.algorithm (algorithm p q (by rw [body,body',eqKey r s]))
  · exact congrArg (fun i => Request.expression (.Block i) none) (eqKey one two)

theorem unique {ws qs rs} (one : List.Forall₂ matchesWrite ws qs)
    (two : List.Forall₂ matchesWrite ws rs) : qs = rs :=
  lists (r := matchesWrite) written one two

theorem entry_unique {count depth block e f} (one : entry count depth block e)
    (two : entry count depth block f) : e = f := by
  cases e <;> cases f <;> simp only [entry] at one two
  · exact congrArg host.Entry.Algorithm (eqKey one.2 two.2)
  · cases one.1.symm.trans two.1
  · cases one.1.symm.trans two.1
  · exact congrArg host.Entry.Expression (eqKey one.2 two.2)

end Dotted

end RustM4.Host.Input
