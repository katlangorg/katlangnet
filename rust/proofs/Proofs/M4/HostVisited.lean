import Proofs.M4.RegionScope

/-! The three components of a visit key are the part tag, the part index
and a context. Directly shared parts use the first enclosing context
that can supply a free name. A single edge retains its incoming context.
Only a successful allocation can put a key into the catalog. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Regions (Incoming)

abbrev Validation := admission.validation.Validation

def Keyed (k : catalog.Key) (q : Part) (r : Usize) : Prop :=
  k.symbols.val = [(address q).1,(address q).2,r] ∧ k.coefficients.val = []

def Visited (c : catalog.Catalog) (q : Part) (r : Usize) : Prop :=
  ∃ k ∈ c.keys.val, Keyed k q r

structure Memo (c : catalog.Catalog) (m : Meter) : Prop where
  names : RustM3.Names.Indexed c
  size : c.keys.val.length ≤ m.storage.val

structure Noted (c : catalog.Catalog) (q : Part) (r : Usize) (fresh : Bool)
    (t : catalog.Catalog) : Prop where
  old : fresh = false → Visited c q r
  kept : ∀ a i, Visited c a i → Visited t a i
  back : ∀ a i, Visited t a i → Visited c a i ∨ (a = q ∧ i = r)

/-- Physical sharing or a context-dependent ancestor can warrant a
visit key. A hit requires both the exact part and its enclosing region. -/
structure Remembers (shared : Prop) (c : catalog.Catalog) (q : Part) (r : Usize)
    (fresh : Bool) (t : catalog.Catalog) : Prop where
  hit : fresh = false ↔ shared ∧ Visited c q r
  saved : ∀ a i, Visited t a i ↔ Visited c a i ∨ (shared ∧ a = q ∧ i = r)

variable {c t : catalog.Catalog} {m w : Meter} {q : Part} {r : Usize}

theorem Memo.grow (h : Memo c m) (a : Advances m w) : Memo c w :=
  ⟨h.names,h.size.trans a.size⟩

theorem Memo.fresh (m : Meter) : ∃ c, catalog.Catalog.new = .ok c ∧ Memo c m ∧
    ∀ q r, ¬Visited c q r :=
  ⟨RustM3.Names.blank,rfl,⟨RustM3.Names.empty,by simp [RustM3.Names.blank]⟩,
    by simp [Visited,RustM3.Names.blank]⟩

theorem Remembers.noted {shared : Prop} {b : Bool} (state : Remembers shared c q r b t) :
    Noted c q r b t :=
  ⟨fun no => (state.hit.mp no).2,fun a i old => (state.saved a i).mpr (.inl old),
    fun a i read => ((state.saved a i).mp read).imp_right And.right⟩

theorem Remembers.skip {shared : Prop} (absent : ¬shared) (c : catalog.Catalog)
    (q : Part) (r : Usize) : Remembers shared c q r true c :=
  ⟨by simp [absent],by simp [absent]⟩

theorem Remembers.active {shared : Prop} (yes : shared) {b : Bool}
    (h : Remembers True c q r b t) : Remembers shared c q r b t := by
  rwa [show shared = True from eq_true yes]

theorem Keyed.part {key : catalog.Key} {a : Part} {i : Usize}
    (own : Keyed key q r) (other : Keyed key a i) : a = q ∧ i = r := by
  have eq := other.1.symm.trans own.1
  simp only [List.cons.injEq,and_true] at eq
  exact ⟨injective (Prod.ext eq.1 eq.2.1),eq.2.2⟩

/-- Probe exactly the key later passed to intern. A hit can bypass the
storage check without conflating different parts or different paths. -/
theorem probe (h : Memo c m) (q : Part) (r : Usize) :
    ∃ k v out, scope.pair (address q).1 (address q).2 = .ok k ∧
      alloc.vec.Vec.push k.symbols r = .ok v ∧
      catalog.Catalog.find c {k with symbols := v} = .ok out ∧
      (out.isSome = true ↔ Visited c q r) := by
  obtain ⟨k,pack,sym,coef⟩ := Ownership.pair (address q).1 (address q).2
  obtain ⟨v,push,eq⟩ := RustM2.push k.symbols r (by simp [sym];have := RustM2.room;omega)
  let key : catalog.Key := {k with symbols := v}
  have keyed : Keyed key q r := ⟨by simp [key,eq,sym],coef⟩
  obtain ⟨out,read,law⟩ := RustM3.Names.find h.names key
  refine ⟨k,v,out,pack,push,read,?_⟩
  cases out with
  | none =>
    refine ⟨by simp,?_⟩
    rintro ⟨other,mem,same⟩
    have equal : other = key := by
      apply RustM3.Names.identical
      simp [RustM3.Names.rank,same.1,keyed.1,same.2,keyed.2]
    exact (law (equal ▸ mem)).elim
  | some i =>
    exact iff_of_true rfl ⟨_,List.mem_of_getElem? law,keyed⟩

theorem Remembers.reuse {shared : Prop} (yes : shared) (old : Visited c q r) :
    Remembers shared c q r false c := by
  refine ⟨by simp [yes,old], fun a i => ⟨Or.inl,?_⟩⟩
  rintro (prior|⟨_,rfl,rfl⟩)
  · exact prior
  exact old

theorem note (h : Memo c m) (room : m.storage.val + 1 ≤ w.storage.val)
    (q : Part) (r : Usize) :
    ∃ k v i b t, scope.pair (address q).1 (address q).2 = .ok k ∧
      alloc.vec.Vec.push k.symbols r = .ok v ∧
      catalog.Catalog.intern c {k with symbols := v} = .ok ((i,b),t) ∧
      Memo t w ∧ Remembers True c q r b t := by
  obtain ⟨k,pack,sym,coef⟩ := Ownership.pair (address q).1 (address q).2
  obtain ⟨v,push,eq⟩ := RustM2.push k.symbols r (by simp [sym];have := RustM2.room;omega)
  let key : catalog.Key := {k with symbols := v}
  have keyed : Keyed key q r := ⟨by simp [key,eq,sym],coef⟩
  have bound := h.size
  obtain ⟨i,b,t,run,ok,get,law⟩ :=
    RustM3.Names.intern h.names key (by have := storage_bound w; omega)
  refine ⟨k,v,i,b,t,pack,push,run,?_,?_⟩
  · refine ⟨ok,?_⟩
    split at law
    · rw [law.2.2,List.length_append,List.length_singleton]
      omega
    · rw [law]
      omega
  · cases b with
    | false =>
      change t = c at law
      subst t
      have old : Visited c q r := ⟨_,List.mem_of_getElem? get,keyed⟩
      refine ⟨by simp [old],fun a j => ⟨Or.inl,?_⟩⟩
      rintro (prior|⟨_,rfl,rfl⟩)
      · exact prior
      exact old
    | true =>
      obtain ⟨new,_,keys⟩ := law
      have absent : ¬Visited c q r := by
        rintro ⟨alt,mem,same⟩
        have equal : alt = key := by
          apply RustM3.Names.identical
          simp [RustM3.Names.rank,same.1,keyed.1,same.2,keyed.2]
        exact new (equal ▸ mem)
      refine ⟨by simp [absent],fun a j => ⟨?_,?_⟩⟩
      · rintro ⟨k',mem,other⟩
        rw [keys,List.mem_append,List.mem_singleton] at mem
        rcases mem with mem|rfl
        · exact .inl ⟨k',mem,other⟩
        · exact .inr ⟨trivial,keyed.part other⟩
      rintro (⟨k',mem,other⟩|⟨_,rfl,rfl⟩)
      · exact ⟨k',by rw [keys]; exact List.mem_append_left _ mem,other⟩
      · exact ⟨_,List.mem_of_getElem? get,keyed⟩

end RustM4.HostRules
