import Proofs.M4.Ownership
import Proofs.M4.Iteration
import Proofs.Names.Index

/-! A production index relates two handles to one value. The search result
is characterized by positions in the original append-only table, without
mentioning the implementation's sorted runs or its binary search. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

structure Aligned {α : Type} (t : scope.Index α) : Prop where
  keys : RustM3.Names.Indexed t.keys
  size : t.keys.keys.val.length = t.entries.val.length

theorem pair (a b : Usize) :
    ∃ k, scope.pair a b = .ok k ∧ k.symbols.val = [a,b] ∧ k.coefficients.val = [] := by
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new _) a (by simp; have := RustM2.room;omega)
  obtain ⟨w,step,out⟩ := RustM2.push v b (by simp [eq];have := RustM2.room;omega)
  simp only [scope.pair,catalog.Key.new,bind_ok,push,step]
  exact ⟨_,rfl,by simp [out,eq],rfl⟩

private theorem eq_key {k k' : catalog.Key} (s : k.symbols.val = k'.symbols.val)
    (c : k.coefficients.val = k'.coefficients.val) : k = k' := by
  apply RustM3.Names.identical
  simp [RustM3.Names.rank,s,c]

variable {α : Type} {t : scope.Index α} {a b : Usize}

theorem indexed (h : Aligned t) (i j : Usize) :
    ∃ out, scope.Index.get t i j = .ok out ∧ Exact t i j out := by
  obtain ⟨k,pack,s,c⟩ := pair i j
  obtain ⟨answer,get,ok⟩ := RustM3.Names.find h.keys k
  rw [scope.Index.get,pack,bind_ok,get,bind_ok]
  cases answer with
  | none =>
    refine ⟨none,rfl,fun x => ⟨by simp,?_⟩⟩
    rintro ⟨u,key,found,f,g,_⟩
    have same := eq_key (s.trans f.symm) (c.trans g.symm)
    subst key
    exact (ok (List.mem_of_getElem? found)).elim
  | some id =>
    change t.keys.keys.val[id.val]? = some k at ok
    have d : (alloc.vec.Vec.deref t.entries).val = t.entries.val := Slice.from_val _ _
    refine ⟨t.entries.val[id.val]?,by simp [fetch,d],fun x => ⟨fun hit => ⟨_,_,ok,s,c,hit⟩,?_⟩⟩
    rintro ⟨u,key,found,f,g,read⟩
    have same := eq_key (s.trans f.symm) (c.trans g.symm)
    subst key
    have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ok).choose
      h.keys.unique).mp (ok.trans found.symm)
    rwa [eq]

theorem searchable (h : Aligned t) : Search t := by
  intro i j answer given
  obtain ⟨r,get,eq⟩ := indexed h i j
  rw [get]
  apply congrArg Result.ok
  cases r with
  | none =>
    cases answer with
    | none => rfl
    | some x => cases (eq x).mpr ((given x).mp rfl)
  | some x => exact ((given x).mpr ((eq x).mp rfl)).symm

theorem usable (s : scope.Scopes) (written : Aligned s.captures)
    (inferred : Aligned s.inferred) (property : Aligned s.properties) :
    Searchable s := ⟨searchable written,searchable inferred,searchable property⟩

theorem empty (α : Type) :
    ∃ t, scope.Index.new α = .ok t ∧ Aligned t ∧ t.entries.val = [] ∧
      ∀ a b, Exact t a b none :=
  ⟨⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩,by simp [scope.Index.new,catalog.Catalog.new,RustM3.Names.blank],⟨RustM3.Names.empty,rfl⟩,rfl,
    by simp [Exact,Entry]⟩

private theorem present {k : catalog.Key} (h : Aligned t) (s : k.symbols.val = [a,b])
    (c : k.coefficients.val = []) :
    k ∈ t.keys.keys.val ↔ ∃ x, Entry t a b x := by
  constructor
  · intro mem
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [h.size] at lt
    exact ⟨_,_,_,get,s,c,List.getElem?_eq_getElem lt⟩
  · rintro ⟨_,i,k',get,f,g,_⟩
    have eq := eq_key (s.trans f.symm) (c.trans g.symm)
    rw [eq]
    exact List.mem_of_getElem? get

private theorem extended {u : scope.Index α} {k : catalog.Key} {x : α}
    (h : Aligned t) (s : k.symbols.val = [a,b]) (c : k.coefficients.val = [])
    (keys : u.keys.keys.val = t.keys.keys.val ++ [k])
    (entries : u.entries.val = t.entries.val ++ [x]) (i j : Usize) (y : α) :
    Entry u i j y ↔ Entry t i j y ∨ (i = a ∧ j = b ∧ y = x) := by
  unfold Entry
  rw [keys,entries]
  constructor
  · rintro ⟨n,k',found,f,g,get⟩
    by_cases earlier : n < t.keys.keys.val.length
    · rw [List.getElem?_append_left earlier] at found
      rw [List.getElem?_append_left (earlier.trans_eq h.size)] at get
      exact .inl ⟨_,_,found,f,g,get⟩
    have le := Nat.le_of_not_gt earlier
    rw [List.getElem?_append_right le] at found
    have n_eq : n = t.keys.keys.val.length := by
      have := (List.getElem?_eq_some_iff.mp found).choose
      simp only [List.length_singleton] at this
      omega
    subst n
    simp at found
    subst k'
    right
    simp [s] at f
    simp [h.size] at get
    exact ⟨f.1.symm,f.2.symm,get.symm⟩
  · rintro (⟨n,k',found,f,g,get⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨n,k',by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose],
        f,g,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]⟩
    · exact ⟨t.keys.keys.val.length,k,by simp,s,c,by simp [h.size]⟩

theorem insert (h : Aligned t) (a b : Usize) (x : α)
    (room : t.entries.val.length < Usize.max) :
    ∃ fresh u, scope.Index.insert t a b x = .ok (fresh,u) ∧ Aligned u ∧
      (fresh = true ↔ ¬∃ y, Entry t a b y) ∧
      if fresh then u.entries.val = t.entries.val ++ [x] ∧
        ∀ i j y, Entry u i j y ↔ Entry t i j y ∨ (i = a ∧ j = b ∧ y = x)
      else u = t := by
  obtain ⟨k,pack,s,c⟩ := pair a b
  obtain ⟨id,fresh,keys,run,ok,read,updated⟩ := RustM3.Names.intern h.keys k (by rwa [h.size])
  rw [scope.Index.insert,pack,bind_ok,run,bind_ok]
  cases fresh
  · change keys = t.keys at updated
    subst keys
    have old := (present h s c).mp (List.mem_of_getElem? read)
    exact ⟨false,t,rfl,h,by simp [old],rfl⟩
  · obtain ⟨new,_,app⟩ := updated
    obtain ⟨v,push,eq⟩ := RustM2.push t.entries x room
    have fresh := mt (present h s c).mpr new
    refine ⟨true,⟨keys,v⟩,?_,⟨ok,?_⟩,by simp [fresh],eq,extended h s c app eq⟩
    · simp [push]
    · simp [app,eq,h.size]

end RustM4.Ownership
