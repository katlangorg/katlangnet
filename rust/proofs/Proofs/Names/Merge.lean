import Proofs.Names.Sort
import Proofs.Frames
import Proofs.Arena

/-! Search each sorted run. Coverage of the index turns an exhausted search into a negative answer about the entire key table. -/

namespace RustM3.Names

open Aeneas.Std katlang_kernel catalog Layout RustM2

section

abbrev Runs := List (Vec Usize)
def addresses (runs : Runs) := runs.flatMap (·.val)

def Sound (ks : List Key) (runs : Runs) :=
  ∀ r ∈ runs, Sorted ks r.val

structure Indexed (c : Catalog) : Prop where
  sound : Sound c.keys.val c.runs.val
  all : ∀ i : Usize, i.val < c.keys.val.length → i ∈ addresses c.runs.val
  count : (addresses c.runs.val).length = c.keys.val.length
  levels : c.runs.val.length ≤ c.keys.val.length
  unique : c.keys.val.Nodup

variable {c : Catalog} {k : Key} {ks : List Key} {runs : Runs}

theorem searchRuns (keys : Vec Key) (k : Key) (ok : Sound keys.val runs)
    (it : Iter (Vec Usize)) (rest : Rest it runs) :
    ∃ r, Catalog.find_loop it keys k = .ok r ∧ Located keys.val (addresses runs) k r := by
  induction runs generalizing it with
  | nil =>
    rw [Catalog.find_loop,exhausted rest]
    exact ⟨none,by simp,by simp [Located,addresses]⟩
  | cons v runs ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    obtain ⟨out,run,h⟩ := lookup (keys := keys.deref) (r := v.deref)
      (by simpa using ok v (by simp)) k
    simp only [deref_val] at h
    rw [Catalog.find_loop,get]
    cases out with
    | some i =>
      exact ⟨some i,by simp [run],by
        change i ∈ _ ∧ _ at h
        exact ⟨List.mem_append_left _ h.1,h.2⟩⟩
    | none =>
      obtain ⟨res,step,found⟩ := ih (fun r mem => ok r (List.mem_cons_of_mem _ mem)) j tail
      refine ⟨res,by simp [run,step],?_⟩
      cases res with
      | none =>
        intro i mem
        rcases List.mem_append.mp mem with e|e
        · exact h i e
        exact found i e
      | some i =>
        change i ∈ _ ∧ _ at found
        exact ⟨List.mem_append_right _ found.1,found.2⟩

theorem find (h : Indexed c) (k : Key) :
    ∃ out, Catalog.find c k = .ok out ∧
      match out with
      | none => k ∉ c.keys.val
      | some i => c.keys.val[i.val]? = some k := by
  have rest : Rest ⟨c.runs.deref,0⟩ c.runs.val := by simp [Rest]
  obtain ⟨r,get,answer⟩ := searchRuns c.keys k h.sound _ rest
  refine ⟨r,by simp [Catalog.find,core.slice.Slice.iter,get],?_⟩
  cases r with
  | some i => exact answer.2
  | none =>
    intro mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp read).choose
    let j := Usize.ofNatCore i (by
      have lt := low.trans_le c.keys.property
      simp [Usize.max,Usize.numBits] at lt ⊢;omega)
    have val : j.val = i := by simp [j]
    exact answer j (h.all j (by rwa [val])) (by rwa [val])

end

/-! Inserting into an empty level or propagating a merged run preserves coverage, cardinality, and the number of levels within one. -/

section

variable {ks : List Key} {prefix' suffix us vs : Runs} {xs ys zs : Run} {v : Vec Usize}

theorem Sound.append (h : Sound ks prefix') (g : Sound ks suffix) :
    Sound ks (prefix'++suffix) := fun r mem => (List.mem_append.mp mem).elim (h r) (g r)

theorem Sound.one (h : Sorted ks xs) {v : Vec Usize} (eq : v.val = xs) :
    Sound ks [v] := by
  intro r mem
  rw [List.mem_singleton.mp mem,eq]
  exact h

theorem Sound.expand (h : Sound ks prefix') (k : Key) :
    Sound (ks++[k]) prefix' := fun r mem => (h r mem).expand _

structure Gathered (ks : List Key) (us : Runs) (carry : Run) (vs : Runs) : Prop where
  sound : Sound ks vs
  count : (addresses vs).length = (addresses us).length + carry.length
  members : ∀ i, i ∈ addresses vs ↔ i ∈ addresses us ∨ i ∈ carry
  levels : vs.length ≤ us.length+1

theorem storeLast (h : Sound ks prefix') (fresh : Sorted ks v.val) :
    Gathered ks prefix' v.val (prefix'++[v]) := by
  exact ⟨h.append (Sound.one fresh rfl),by simp [addresses],
    fun _ => by simp [addresses],by simp⟩

theorem storeHere (h : Sound ks (prefix'++suffix)) (fresh : Sorted ks v.val)
    (u : Vec Usize) (e : u.val = []) :
    Gathered ks (prefix'++u::suffix) v.val (prefix'++v::suffix) := by
  refine ⟨?_,by simp [addresses,e];omega,?_,by simp⟩
  · intro r mem
    simp at mem
    rcases mem with a|rfl|b
    · exact h r (List.mem_append_left _ a)
    · exact fresh
    exact h r (List.mem_append_right _ b)
  intro i
  simp [addresses,e]
  simp only [or_left_comm,or_comm]

theorem propagate {u blank : Vec Usize}
    (tail : Gathered ks (prefix'++blank::suffix) zs vs) (empty : blank.val = [])
    (merge : Combined ks u.val ys zs) :
    Gathered ks (prefix'++u::suffix) ys vs := by
  refine ⟨tail.sound,?_,?_,by simpa using tail.levels⟩
  · rw [tail.count,merge.length]
    simp [addresses,empty];omega
  intro i
  rw [tail.members,merge.members]
  simp [addresses,empty]
  simp only [or_assoc,or_left_comm,or_comm]

end

/-! A level either accepts the new run or passes a merge to the next level. Already consumed levels are empty. -/

section

variable {c : Catalog} {u : Vec Usize} {i : Usize}

theorem extendEnd (carry : Vec Usize) (past : c.runs.val[i.val]? = none)
    (room : c.runs.val.length < Usize.max) :
    Catalog.extend_loop c carry i = .ok (c.keys,Arena.snoc c.runs carry room) := by
  rw [Catalog.extend_loop]
  have location := update c.runs i
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [lift,alloc.vec.Vec.deref_mut,location,past,Slots.untouched,Arena.append _ _ room]

theorem extendHere (carry : Vec Usize) (get : c.runs.val[i.val]? = some u) (empty : u.val = []) :
    Catalog.extend_loop c carry i = .ok (c.keys,write c.runs i carry) := by
  rw [Catalog.extend_loop]
  have location := update c.runs i
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [lift,alloc.vec.Vec.deref_mut,location,get,alloc.vec.Vec.is_empty,empty,write]

def advanceRun (c : Catalog) (i : Usize) :=
  {c with runs := write c.runs i (alloc.vec.Vec.new _)}

theorem extendNext (carry v : Vec Usize) (get : c.runs.val[i.val]? = some u)
    (full : u.val ≠ []) (step : catalog.merge c.keys.deref u.deref carry.deref = .ok v) :
    Catalog.extend_loop c carry i = Catalog.extend_loop (advanceRun c i) v (inc i) := by
  rw [Catalog.extend_loop]
  have location := update c.runs i
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [lift,alloc.vec.Vec.deref_mut,location,get,alloc.vec.Vec.is_empty,full,inc,advanceRun,step,write]

theorem writeLevel (before after : Runs) (r : Vec (Vec Usize)) (v : Vec Usize)
    (eq : r.val = before ++ u :: after) (atIndex : i.val = before.length) :
    (write r i v).val = before ++ v :: after := by
  rw [write_val,eq,atIndex,List.set_append_right _ _ le_rfl]
  simp

end

end RustM3.Names
