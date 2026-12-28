import Relations.M4.HostRules
import Proofs.M4.Priority
import Proofs.M4.Index
import Proofs.M4.HostMeter

/-! The table of alias contexts. A number stands for one list of
declaring bodies, and every list has at most one number. A slot, once
added, never changes, so earlier numbers keep their meaning. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership

abbrev Chains := admission.aliases.Chains

inductive Coded (xs : List admission.aliases.Level) : Usize → Path → Prop where
  | nil : Coded xs 0#usize []
  | cons {k q o p j} : xs[j]? = some ⟨q,o⟩ → k.val = j+1 → Coded xs q p → Coded xs k (o::p)

variable {xs ys : List admission.aliases.Level} {c d : Chains} {p q : Path}
  {j k : Usize} {g : graph.Graph} {keep : graph.Instance → Bool}
  {order : admission.order.Order}

theorem Coded.same (a : Coded xs k p) (b : Coded xs k q) : p = q := by
  induction a generalizing q with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ n _ => simp at n
  | @cons k' _ _ _ i get n _ ih =>
    cases b with
    | nil => simp at n
    | @cons _ _ _ _ i' get' n' rest =>
      have eq : i' = i := by omega
      subst eq
      rw [get] at get'
      cases get'
      rw [ih rest]

theorem Coded.grow (a : Coded xs k p) (more : ∃ zs, ys = xs ++ zs) : Coded ys k p := by
  obtain ⟨zs,rfl⟩ := more
  induction a with
  | nil => exact .nil
  | cons get n _ ih =>
    exact .cons ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose).trans get) n ih

theorem Coded.zero (a : Coded xs 0#usize p) : p = [] := a.same .nil

/-- Every slot belongs to a listed context, and the hash table finds it. -/
structure Contexts (c : Chains) : Prop where
  ok : Aligned c.links
  size : c.links.entries.val.length = c.slots.val.length
  link : ∀ q o k, Entry c.links q o k ↔ ∃ j, c.slots.val[j]? = some ⟨q,o⟩ ∧ k.val = j+1

theorem one {α : Type} {t : scope.Index α} (h : Aligned t) {a b : Usize} {x y : α}
    (l : Entry t a b x) (r : Entry t a b y) : x = y := by
  obtain ⟨out,_,exact⟩ := indexed h a b
  have := ((exact x).mpr l).symm.trans ((exact y).mpr r)
  exact Option.some.inj this

theorem Contexts.number (h : Contexts c) (a : Coded c.slots.val j p)
    (b : Coded c.slots.val k p) : j = k := by
  induction p generalizing j k with
  | nil =>
    cases a
    cases b
    rfl
  | cons o p ih =>
    cases a with
    | cons get n rest =>
      cases b with
      | cons get' n' rest' =>
        cases ih rest rest'
        exact one h.ok ((h.link _ _ _).mpr ⟨_,get,n⟩) ((h.link _ _ _).mpr ⟨_,get',n'⟩)

/-- The table can only grow, and the finished chains stay as they are. -/
structure Grows (c d : Chains) : Prop where
  slots : ∃ more, d.slots.val = c.slots.val ++ more
  known : d.known = c.known

theorem Grows.refl (c : Chains) : Grows c c := ⟨⟨[],by simp⟩,rfl⟩

theorem Grows.trans {e : Chains} (a : Grows c d) (b : Grows d e) : Grows c e := by
  obtain ⟨x,hx⟩ := a.slots
  obtain ⟨y,hy⟩ := b.slots
  exact ⟨⟨x ++ y,by rw [hy,hx,List.append_assoc]⟩,b.known.trans a.known⟩

theorem Grows.held (a : Grows c d) (h : Coded c.slots.val k p) : Coded d.slots.val k p :=
  h.grow a.slots

/-- The listed bodies are the ones that the declaration tour marked. -/
structure Listing (order : admission.order.Order) (keep : graph.Instance → Bool) : Prop where
  ok : Aligned order.active
  marks : ∀ i, keep i = true ↔ Entry order.active i 0#usize ()

theorem extend (h : Contexts c) (marks : Listing order keep) {o : graph.Instance}
    {a : graph.Algorithm} (get : body g o = some a) (code : Coded c.slots.val k p)
    {m : Meter} (room : c.slots.val.length ≤ m.storage.val) :
    ∃ r d t q, admission.aliases.Chains.extend c g order k o m = .ok (r,d,t) ∧ Contexts d ∧
      Grows c d ∧ Advances m t ∧ d.slots.val.length ≤ t.storage.val ∧ Coded d.slots.val r q ∧
      q <:+ inside g keep o p ∧ (t.failure = none → q = inside g keep o p) := by
  have read : graph.Graph.body g o = .ok a := (Admit.body_iff ..).mpr get
  obtain ⟨z,start,first⟩ : ∃ z, (if core.option.Option.is_some a.module then Result.ok 0#usize
      else .ok k) = .ok z ∧ Coded c.slots.val z (outside g o p) := by
    have eq : rooted g o = a.module.isSome := by simp [rooted,get]
    cases shape : a.module with
    | none =>
      refine ⟨k,by simp [core.option.Option.is_some],?_⟩
      simpa [outside,eq,shape] using code
    | some _ =>
      refine ⟨0#usize,by simp [core.option.Option.is_some],?_⟩
      simpa [outside,eq,shape] using Coded.nil
  obtain ⟨answer,look,exact⟩ := indexed marks.ok o 0#usize
  rw [admission.aliases.Chains.extend,read,bind_ok]
  simp only [start,bind_ok,look]
  cases answer with
  | none =>
    have off : keep o = false := by
      rw [←Bool.not_eq_true,marks.marks]
      intro hit
      exact nomatch (exact ()).mpr hit
    have goal : inside g keep o p = outside g o p := by simp [inside,off]
    rw [goal]
    exact ⟨z,c,m,_,by simp [core.option.Option.is_none],h,.refl c,.refl m,room,first,
      List.suffix_refl _,fun _ => rfl⟩
  | some u =>
    have on : keep o = true := (marks.marks o).mpr ((exact ()).mp rfl)
    have goal : inside g keep o p = o :: outside g o p := by simp [inside,on]
    rw [goal]
    obtain ⟨t,find,hit⟩ := indexed h.ok z o
    simp only [core.option.Option.is_none,find,bind_ok]
    cases t with
    | some n =>
      obtain ⟨j,slot,num⟩ := (h.link _ _ _).mp ((hit n).mp rfl)
      exact ⟨n,c,m,_,rfl,h,.refl c,.refl m,room,.cons slot num first,List.suffix_refl _,fun _ => rfl⟩
    | none =>
      have fresh : ¬∃ y, Entry c.links z o y := by
        rintro ⟨y,old⟩
        exact nomatch (hit y).mpr old
      obtain ⟨allowed,t,bill,adv,good,charged⟩ := allocated m budget.ENTRY
      rw [bill,bind_ok]
      cases allowed
      · exact ⟨z,c,t,_,rfl,h,.refl c,adv,room.trans adv.size,first,List.suffix_cons _ _,
          fun clean => False.elim (Bool.false_ne_true (good.mpr clean))⟩
      have fits := entry_room (charged rfl)
      have small : c.slots.val.length < Usize.max := by have := storage_bound t; omega
      obtain ⟨v,push,eq⟩ := RustM2.push c.slots ⟨z,o⟩ small
      obtain ⟨b,w,put,ok,new,change⟩ := insert h.ok z o (alloc.vec.Vec.len v)
        (by rw [h.size];exact small)
      have isNew : b = true := new.mpr fresh
      subst isNew
      simp only [↓reduceIte] at change
      have len : (alloc.vec.Vec.len v).val = c.slots.val.length + 1 := by simp [eq]
      have at_end : v.val[c.slots.val.length]? = some ⟨z,o⟩ := by simp [eq]
      have more : ∃ zs, v.val = c.slots.val ++ zs := ⟨_,eq⟩
      have last : Coded v.val (alloc.vec.Vec.len v) (o :: outside g o p) :=
        .cons at_end len (first.grow more)
      refine ⟨alloc.vec.Vec.len v,{c with slots := v, links := w},t,_,by simp [push,put],
        ⟨ok,by simp [change.1,eq,h.size],?_⟩,⟨more,rfl⟩,adv,?_,last,List.suffix_refl _,fun _ => rfl⟩
      · intro q o' n
        change Entry w q o' n ↔ ∃ j, v.val[j]? = some ⟨q,o'⟩ ∧ n.val = j+1
        rw [change.2,h.link]
        constructor
        · rintro (⟨j,slot,num⟩|⟨rfl,rfl,rfl⟩)
          · refine ⟨j,?_,num⟩
            rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
            exact slot
          · exact ⟨_,at_end,len⟩
        · rintro ⟨j,slot,num⟩
          by_cases old : j < c.slots.val.length
          · rw [eq,List.getElem?_append_left old] at slot
            exact .inl ⟨j,slot,num⟩
          have bound := (List.getElem?_eq_some_iff.mp slot).choose
          simp only [eq,List.length_append,List.length_singleton] at bound
          have at' : j = c.slots.val.length := by omega
          subst at'
          rw [at_end] at slot
          cases slot
          exact .inr ⟨rfl,rfl,RustM2.eqval.mpr (by rw [num,len])⟩
      · change v.val.length ≤ t.storage.val
        rw [eq,List.length_append,List.length_singleton]
        omega

theorem blank :
    ∃ c, admission.aliases.Chains.new = .ok c ∧ Contexts c ∧ c.slots.val = [] ∧
      Aligned c.known ∧ c.known.entries.val = [] ∧ ∀ i k, ¬Entry c.known i k () := by
  obtain ⟨i,make,ok,len,none⟩ := empty admission.aliases.Scope
  obtain ⟨j,make',ok',len',none'⟩ := empty Unit
  simp only [admission.aliases.Chains.new,make,make',bind_ok]
  refine ⟨_,rfl,⟨ok,by simp [len],?_⟩,rfl,ok',len',?_⟩
  · intro q o k
    constructor
    · intro hit
      exact nomatch (none q o k).mpr hit
    · rintro ⟨j,get,_⟩
      simp at get
  · intro a b hit
    exact nomatch (none' a b ()).mpr hit

end RustM4.HostRules
