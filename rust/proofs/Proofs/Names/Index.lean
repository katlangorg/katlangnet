import Proofs.Names.Merge
import Proofs.Names.Spelling
import Proofs.Fragment.Supply

/-! Induction over the remaining levels proves termination of the carry and preservation of the run invariant. -/

namespace RustM3.Names

open Aeneas.Std katlang_kernel catalog Layout RustM2

section

theorem gather (suffix : Runs) (c : Catalog) (carry : Vec Usize) (before : Runs)
    (level : Usize) (len : level.val = before.length)
    (shape : c.runs.val = before ++ suffix)
    (sound : Sound c.keys.val c.runs.val) (fresh : Sorted c.keys.val carry.val)
    (space : c.runs.val.length < Usize.max)
    (bound : (addresses c.runs.val).length + carry.val.length ≤ Usize.max) :
    ∃ vs, Catalog.extend_loop c carry level = .ok (c.keys,vs) ∧
      Gathered c.keys.val c.runs.val carry.val vs.val := by
  induction suffix generalizing c carry before level with
  | nil =>
    simp at shape
    have past : c.runs.val[level.val]? = none := by simp [shape,len]
    refine ⟨_,extendEnd carry past space,?_⟩
    rw [Arena.list]
    exact storeLast sound fresh
  | cons r rs ih =>
    have get : c.runs.val[level.val]? = some r := by simp [shape,len]
    by_cases empty : r.val = []
    · refine ⟨_,extendHere carry get empty,?_⟩
      rw [writeLevel _ _ _ _ shape len,shape]
      apply storeHere _ fresh r empty
      intro v mem
      apply sound
      simp only [shape,List.mem_append,List.mem_cons] at *
      tauto
    have full := sound r (List.mem_of_getElem? get)
    rw [shape] at bound
    simp [addresses] at bound
    obtain ⟨v,run,ok⟩ := merge (keys := c.keys.deref) (a := r.deref) (b := carry.deref)
      (by simpa using full) (by simpa using fresh) (by simp;omega)
    simp only [deref_val] at ok
    let blank := alloc.vec.Vec.new Usize
    let d := advanceRun c level
    have eq : d.runs.val = before ++ blank::rs := writeLevel _ _ _ _ shape len
    have next : d.runs.val = (before++[blank]) ++ rs := by simp [eq]
    have remain : d.runs.val.length < Usize.max := by simpa [d,advanceRun,write_val] using space
    have valid : Sound d.keys.val d.runs.val := by
      intro u mem
      simp [eq] at mem
      rcases mem with a|rfl|b
      · exact sound _ (by simp [shape,a])
      · exact ⟨by simp [blank],by simp [blank]⟩
      exact sound _ (by simp [shape,b])
    have cap : (addresses d.runs.val).length + v.val.length ≤ Usize.max := by
      simp [addresses,eq,blank,ok.length];omega
    have high : level.val < Usize.max := (List.getElem?_eq_some_iff.mp get).choose.trans space
    obtain ⟨vs,extend,packed⟩ := ih d v (before++[blank]) (inc level)
      (by simp [inc_val _ high,len]) next valid ok.sorted remain cap
    refine ⟨vs,(extendNext carry v get empty run).trans extend,?_⟩
    rw [eq] at packed
    rw [shape]
    exact propagate packed (by simp [blank]) ok

end

/-! A new class gets the next index. An existing name returns its unique earlier index and changes no table. -/

section

variable {c : Catalog} {k : Key}

theorem fresh (h : Indexed c) (new : k ∉ c.keys.val)
    (room : c.keys.val.length < Usize.max) :
    let id := Arena.fresh c.keys
    let keys := Arena.snoc c.keys k room
    let d := {c with keys}
    let init := alloc.vec.Vec.with_capacity Usize 1#usize
    ∃ carry out, alloc.vec.Vec.push init id = .ok carry ∧ Catalog.extend d carry = .ok out ∧
      out.keys.val = c.keys.val ++ [k] ∧ Indexed out := by
  intro id keys d init
  have huge := RustM2.room
  obtain ⟨carry,put,single⟩ := RustM2.push init id
    (by simp [init,alloc.vec.Vec.with_capacity];omega)
  simp [init,alloc.vec.Vec.with_capacity] at single
  have count : d.keys.val = c.keys.val ++ [k] := Arena.list c.keys k room
  have ok : Sorted d.keys.val carry.val := by
    rw [single,count]
    exact ⟨by simp [id,Arena.index],by simp⟩
  have sound : Sound d.keys.val d.runs.val := by rw [count];exact h.sound.expand k
  have cap : (addresses d.runs.val).length + carry.val.length ≤ Usize.max := by
    simp [d,h.count,single];omega
  obtain ⟨rs,step,safe⟩ := gather d.runs.val d carry [] 0#usize (by simp)
    (by simp) sound ok (h.levels.trans_lt room) cap
  refine ⟨carry,⟨d.keys,rs⟩,put,by simp [Catalog.extend,step],count,
    safe.sound,?_,?_,?_,?_⟩
  · intro j low
    change j.val < d.keys.val.length at low
    rw [count,List.length_append] at low
    change j ∈ addresses rs.val
    rw [safe.members]
    by_cases earlier : j.val < c.keys.val.length
    · exact .inl (h.all _ earlier)
    right
    simp only [single,List.mem_singleton,eqval,id,Arena.index]
    simp at low;omega
  · change (addresses rs.val).length = d.keys.val.length
    rw [safe.count,count,single]
    simp [d,h.count]
  · change rs.val.length ≤ d.keys.val.length
    rw [count]
    rw [List.length_append,List.length_singleton]
    exact safe.levels.trans (Nat.add_le_add_right h.levels 1)
  change d.keys.val.Nodup
  rw [count,List.nodup_append]
  exact ⟨h.unique,by simp,by simp;intro a mem eq;exact new (eq ▸ mem)⟩

theorem intern (h : Indexed c) (k : Key) (room : c.keys.val.length < Usize.max) :
    ∃ i added d, Catalog.intern c k = .ok ((i,added),d) ∧ Indexed d ∧
      d.keys.val[i.val]? = some k ∧
      if added then k ∉ c.keys.val ∧ i.val = c.keys.val.length ∧ d.keys.val = c.keys.val ++ [k]
      else d = c := by
  obtain ⟨answer,get,ok⟩ := find h k
  cases answer with
  | none =>
    obtain ⟨carry,d,push,extend,eq,valid⟩ := fresh h ok room
    have read : d.keys.val[(Arena.fresh c.keys).val]? = some k := by
      simp [Arena.index,eq]
    refine ⟨Arena.fresh c.keys,true,d,?_,valid,read,ok,Arena.index _,eq⟩
    simp only [Arena.fresh] at push extend ⊢
    simp [Catalog.intern,get,Arena.append _ _ room,push,extend]
  | some i => exact ⟨i,false,c,by simp [Catalog.intern,get],h,ok,rfl⟩

def blank : Catalog := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

theorem empty : Indexed blank := by
  constructor <;> simp [Sound,blank,addresses]

end

/-! Every distinct M2 parameter appends its class. Earlier spelling equality would contradict the no-repeated-name premise. -/

section

variable {text : Text} {s : Span} {ps : List syntax.Parameter} {c : Catalog}

theorem key (ok : NameAt text s) (length : text.val.length ≤ 2097152) :
    ∃ k, Key.name text s = .ok k ∧ KeyOf text s k := by
  let k : Key := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  have huge := spaceForSource
  obtain ⟨r,get,coeff,units⟩ := writeText (k := k) ok.ordered ok.bound (by
    simp [k,unitsAt];omega)
  refine ⟨r,?_,?_⟩
  · simpa [Key.name,Key.new,k] using get
  simp [KeyOf,rank,coeff,units,k,digits]

def Spelled (text : Text) (c : Catalog) (ps : List syntax.Parameter) :=
  List.Forall₂ (fun k (p : syntax.Parameter) => KeyOf text p.name k) c.keys.val ps

theorem absent (known : Spelled text c ps) {k : Key} (valid : KeyOf text s k)
    (miss : ident text s ∉ names text ps) : k ∉ c.keys.val := by
  unfold Spelled at known
  generalize c.keys.val = ks at known ⊢
  induction known with
  | nil => simp
  | @cons x y xs ys first _ ih =>
    simp only [names,List.map_cons,List.mem_cons,not_or] at miss
    intro mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact miss.1 (valid.spells first)
    exact ih miss.2 e

theorem next (h : Indexed c) (known : Spelled text c ps) (p : syntax.Parameter)
    (valid : NameAt text p.name) (miss : ident text p.name ∉ names text ps)
    (length : text.val.length ≤ 2097152) (room : ps.length < Usize.max) :
    ∃ k i d, Key.name text p.name = .ok k ∧ Catalog.intern c k = .ok ((i,true),d) ∧
      i.val = ps.length ∧ Indexed d ∧ Spelled text d (ps++[p]) := by
  obtain ⟨k,get,atK⟩ := key valid length
  have fresh := absent known atK miss
  have size := List.Forall₂.length_eq known
  obtain ⟨i,new,d,ins,ok,read,law⟩ := intern h k (by omega)
  cases new with
  | false =>
    change d = c at law
    rw [law] at read
    exact False.elim (fresh (List.mem_of_getElem? read))
  | true =>
    change k ∉ c.keys.val ∧ i.val = c.keys.val.length ∧ d.keys.val = c.keys.val ++ [k] at law
    refine ⟨k,i,d,get,ins,law.2.1.trans size,ok,?_⟩
    rw [Spelled,law.2.2]
    exact Fragment.snocPair known atK

end

end RustM3.Names
