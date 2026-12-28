import Proofs.M4.Patterns
import Proofs.M4.Charges
import Proofs.M4.ExistingIndex

/-! The exact domain of the sparse row table is the first-occurrence
sequence of all binder names. No sorting by key or name is involved. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

structure Initialized (keys : scope.Index Usize) (order : Vec Bucket)
    (sig : List graph.Name) : Prop where
  address : Addressed keys sig
  stored : Stored (alloc.vec.Vec.deref order) sig (fun _ => [])
  length : keys.entries.val.length = sig.length

theorem memorize (xs : List graph.Pattern) (p : graph.Pattern) :
    Patterns.binders (xs ++ [p]) =
    match Patterns.capture p with
    | none => Patterns.binders xs
    | some n => if n ∈ Patterns.binders xs then Patterns.binders xs
        else Patterns.binders xs ++ [n] := by
  unfold Patterns.binders
  rw [List.filterMap_append,List.eraseDups_append]
  cases eq : Patterns.capture p with
  | none => simp [eq]
  | some n =>
    by_cases h : n ∈ xs.filterMap Patterns.capture <;>
      simp [eq,List.cons_removeAll,List.eraseDups_cons,h,List.mem_eraseDups]

variable {sig : List graph.Name} {keys : scope.Index Usize} {order : Vec Bucket}

theorem Initialized.slot (ready : Initialized keys order sig) (n : graph.Name) :
    (∃ i, Ownership.Entry keys n 0#usize i) ↔ n ∈ sig := by
  simp only [ready.address.positions]
  constructor
  · rintro ⟨_,read⟩
    exact List.mem_of_getElem? read
  · intro mem
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [←ready.length] at lt
    have below := lt.trans_le keys.entries.property
    let j := Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at below ⊢;omega)
    exact ⟨j,by simpa [j] using get⟩

theorem Initialized.extend (ready : Initialized keys order sig) {n : graph.Name}
    (fresh : n ∉ sig) {keys' : scope.Index Usize} (ok : Ownership.Aligned keys')
    (size : keys'.entries.val = keys.entries.val ++ [alloc.vec.Vec.len order])
    (lookup : ∀ i j y, Ownership.Entry keys' i j y ↔ Ownership.Entry keys i j y ∨
      (i = n ∧ j = 0#usize ∧ y = alloc.vec.Vec.len order))
    {order' : Vec Bucket} (push : order'.val = order.val ++ [⟨n,alloc.vec.Vec.new _⟩]) :
    Initialized keys' order' (sig ++ [n]) := by
  have eq : order.val.map (·.name) = sig := by simpa using ready.stored.names
  have len : order.val.length = sig.length := by simpa using congrArg List.length eq
  have empty : ∀ b ∈ order.val, b.rows.val.map UScalar.val = [] := by simpa using ready.stored.rows
  refine ⟨⟨ok,?_,?_⟩,⟨?_,?_⟩,by simp [size,ready.length]⟩
  · simp [List.nodup_append,ready.address.distinct]
    intro x hx h
    exact fresh (by rwa [←UScalar.eq_of_val_eq h])
  · intro m j
    rw [lookup,ready.address.positions]
    by_cases lt : j.val < sig.length
    · have ne : j ≠ alloc.vec.Vec.len order := by
        intro h
        have := UScalar.val_eq_of_eq h
        simp [len] at this
        omega
      simp [ne,List.getElem?_append_left lt]
    · have ge := Nat.le_of_not_gt lt
      rw [List.getElem?_eq_none ge,List.getElem?_append_right ge]
      by_cases endAt : j.val = sig.length
      · simp [eqval,len,endAt,eq_comm]
      · simp [eqval,len,endAt,List.getElem?_eq_none (show [n].length ≤ j.val-sig.length
          from by simp; omega)]
  · simpa [push] using congrArg (· ++ [n]) eq
  · rw [show (alloc.vec.Vec.deref order').val = order'.val from Slice.from_val _ _,push]
    simp only [List.mem_append,List.mem_singleton]
    rintro b (hb|rfl)
    · exact empty b hb
    · simp

private theorem loop {g : graph.Graph} {c : walk.PatternWalk} {ps : List graph.Pattern}
    (walk : Patterns.Ready g c ps) (xs : List graph.Pattern)
    (ready : Initialized keys order (Patterns.binders xs))
    (room : (Patterns.binders (xs ++ ps)).length ≤ Usize.max) :
    ∃ k o, exposure.rows.signature_loop g keys order c = .ok (k,o) ∧
      Initialized k o (Patterns.binders (xs ++ ps)) := by
  induction ps generalizing c xs keys order with
  | nil =>
    obtain ⟨d,get,_⟩ := Patterns.advance walk
    exact ⟨keys,order,by rw [exposure.rows.signature_loop,get];simp,by simpa using ready⟩
  | cons p ps ih =>
    obtain ⟨d,get,next⟩ := Patterns.advance walk
    have tail : Patterns.Ready g d ps := next
    rw [exposure.rows.signature_loop,get]
    simp
    have same : xs ++ p::ps = (xs ++ [p]) ++ ps := by simp
    rw [same] at room ⊢
    cases kind : p.kind with
    | Bind b =>
      have know : Patterns.capture p = some b.name := by simp [Patterns.capture,kind]
      by_cases prior : b.name ∈ Patterns.binders xs
      · have run := Ownership.reuse ready.address.table (alloc.vec.Vec.len order)
          ((ready.slot b.name).mpr prior)
        have eq : Patterns.binders (xs ++ [p]) = Patterns.binders xs := by
          simp [memorize,know,prior]
        simp [run]
        rw [same]
        exact ih tail (xs ++ [p]) (by rwa [eq]) room
      have names : Patterns.binders (xs ++ [p]) = Patterns.binders xs ++ [b.name] := by
        simp [memorize,know,prior]
      have one : (Patterns.binders (xs ++ [p])).Nodup := by
        rw [names,List.nodup_append]
        refine ⟨ready.address.distinct,by simp,?_⟩
        intro x hx y hy eq
        exact prior (by rwa [← (eq.trans (List.mem_singleton.mp hy))])
      have subset : Patterns.binders (xs ++ [p]) ⊆ Patterns.binders ((xs ++ [p]) ++ ps) := by
        intro n mem
        simp only [Patterns.binders,List.mem_eraseDups] at mem ⊢
        rw [List.filterMap_append]
        exact List.mem_append_left _ mem
      have spare := (one.length_le_of_subset subset).trans room
      rw [names,List.length_append,List.length_singleton] at spare
      obtain ⟨fresh,k,run,ok,new,more⟩ := Ownership.insert ready.address.table b.name 0#usize
        (alloc.vec.Vec.len order) (by rw [ready.length];omega)
      have yes := new.mpr (mt (ready.slot b.name).mp prior)
      subst fresh
      obtain ⟨size,lookup⟩ := more
      have len := congrArg List.length ready.stored.names
      simp at len
      obtain ⟨o,push,eq⟩ := RustM2.push order ⟨b.name,alloc.vec.Vec.new _⟩ (by omega)
      have init := ready.extend prior ok size lookup eq
      simp [run,push]
      rw [same]
      exact ih tail (xs ++ [p]) (by rwa [names]) room
    | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
      have eq : Patterns.binders (xs ++ [p]) = Patterns.binders xs := by
        simp [memorize,Patterns.capture,kind]
      exact ih tail (xs ++ [p]) (by rwa [eq]) room

theorem initialized :
    ∃ k, scope.Index.new Usize = .ok k ∧
      Initialized k (alloc.vec.Vec.new _) (Patterns.binders []) := by
  obtain ⟨k,create,aligned,empty,absent⟩ := Ownership.empty Usize
  have init : Initialized k (alloc.vec.Vec.new _) (Patterns.binders []) := by
    refine ⟨⟨aligned,by simp [Patterns.binders],?_⟩,⟨by simp [Patterns.binders],by simp⟩,
      by simp [Patterns.binders,empty]⟩
    intro n j
    rw [←absent n 0#usize j]
    simp [Patterns.binders]
  exact ⟨k,create,init⟩

theorem signature {g : graph.Graph} {id : graph.Patterns} {v : Vec graph.Pattern}
    {ps : List graph.Pattern} (read : g.patterns.val[id.val]? = some v)
    (tree : Patterns.Expansion g v.val ps) (space : (Patterns.binders ps).length ≤ Usize.max) :
    ∃ k o, exposure.rows.signature g id = .ok (k,o) ∧ Initialized k o (Patterns.binders ps) := by
  obtain ⟨c,start,walk⟩ := Patterns.start read tree
  obtain ⟨k,create,init⟩ := initialized
  obtain ⟨keys',order',run,done⟩ := loop walk [] init (by simpa using space)
  exact ⟨keys',order',by simp [exposure.rows.signature,create,start,run],by simpa using done⟩

end RustM4.Rows
