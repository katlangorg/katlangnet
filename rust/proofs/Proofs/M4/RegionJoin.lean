import Proofs.M4.RegionNames

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

private theorem joining (table : Table g d) (aligned : Aligned s.members)
    (known : ∀ i, l = some i → Declares g s.members i)
    (h : Packed g d root l u) {it : Iter graph.Name} (rest : Rest it ns)
    (src : ∀ a ∈ ns, Used g d root a) :
    ∃ v, admission.regions.Union.join_loop it u s = .ok v ∧ Packed g d root l v ∧
      ∀ a, a ∈ v.names.val ↔ a ∈ u.names.val ∨ a ∈ ns ∧ ¬Hidden g l a := by
  induction ns generalizing it u with
  | nil =>
    refine ⟨u,?_,h,by simp⟩
    rw [admission.regions.Union.join_loop,exhausted rest,bind_ok]
    rfl
  | cons n ns ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    obtain ⟨v,run,ok,list⟩ := add table aligned known h (src n List.mem_cons_self)
    obtain ⟨z,next,final,all⟩ := ih ok tail (fun a mem => src a (List.mem_cons_of_mem _ mem))
    refine ⟨z,?_,final,?_⟩
    · rw [admission.regions.Union.join_loop,get,bind_ok]
      simp only [uncurry_apply_pair,run,bind_ok,next]
    intro a
    by_cases same : a = n
    · subst a
      simp only [all,list,List.mem_cons]
      tauto
    simp [all,list,same]

theorem join (table : Table g d) (aligned : Aligned s.members)
    (known : ∀ i, l = some i → Declares g s.members i) (h : Packed g d root l u)
    (names : Slice graph.Name) (src : ∀ a ∈ names.val, Used g d root a) (m : Meter) :
    ∃ v w, admission.regions.Union.join u s names m = .ok (v,w) ∧ Advances m w ∧
      Packed g d root l v ∧ (w.failure = none →
        ∀ a, a ∈ v.names.val ↔ a ∈ u.names.val ∨ a ∈ names.val ∧ ¬Hidden g l a) := by
  obtain ⟨b,w,run,billed,_,iff⟩ := charged m (Slice.len names)
  cases b with
  | false =>
    exact ⟨u,w,by simp [admission.regions.Union.join,run],billed,h,
      fun clean => (Bool.false_ne_true (iff.mpr clean)).elim⟩
  | true =>
    obtain ⟨v,loop,final,all⟩ := joining table aligned known h (rest_start names) src
    exact ⟨v,w,by simp [admission.regions.Union.join,run,core.slice.Slice.iter,loop],
      billed,final,fun _ => all⟩

/-- Slot zero represents the empty list, including before the first insertion. -/
def Row (r : Store) (k : Usize) (ns : List graph.Name) : Prop :=
  ∃ v, r.lists.val[k.val]? = some v ∧ v.val = ns

def ReadsAt (r : Store) (p : Part) (k : Usize) (ns : List graph.Name) : Prop :=
  (∃ o, Exact r.places (address p).1 (address p).2 o ∧ o.getD 0#usize = k) ∧ Row r k ns

def Free (r : Store) (p : Part) (n : graph.Name) : Prop :=
  ∃ k ns, ReadsAt r p k ns ∧ n ∈ ns

theorem Row.same {k ms} (a : Row r k ns) (b : Row r k ms) : ns = ms := by
  obtain ⟨v,read,rfl⟩ := a
  obtain ⟨w,read',rfl⟩ := b
  cases read.symm.trans read'
  rfl

theorem ReadsAt.place {k} (ok : Aligned r.places) (a : ReadsAt r p k ns) :
    admission.regions.Regions.place r p = .ok k := by
  obtain ⟨⟨o,h,rfl⟩,_⟩ := a
  obtain ⟨z,get,same⟩ := indexed ok (address p).1 (address p).2
  have eq : z = o := by
    cases z with
    | none =>
      cases o with
      | none => rfl
      | some v => cases (same v).mpr ((h v).mp rfl)
    | some v => exact ((h v).mpr ((same v).mp rfl)).symm
  subst z
  rw [admission.regions.Regions.place,key,bind_ok]
  cases pair : address p
  rw [pair] at get
  cases o <;> simp [get]

theorem ReadsAt.names {k} (ok : Aligned r.places) (a : ReadsAt r p k ns) :
    ∃ v, admission.regions.Regions.names r p = .ok v ∧ v.val = ns := by
  obtain ⟨v,read,eq⟩ := a.2
  exact ⟨alloc.vec.Vec.deref v,by simp [admission.regions.Regions.names,a.place ok,fetch,read],
    by simpa using eq⟩

theorem ReadsAt.free {k} (ok : Aligned r.places) (a : ReadsAt r p k ns) :
    Free r p n ↔ n ∈ ns := by
  refine ⟨?_,fun mem => ⟨k,ns,a,mem⟩⟩
  rintro ⟨i,ms,b,mem⟩
  cases Result.ok_injective ((b.place ok).symm.trans (a.place ok))
  rwa [←Row.same b.2 a.2]

/-- A negative answer is useful only when no submitted property
anywhere can provide a head of this list. Retain all the syntactic
mentions, including those without a possible declaration. -/
def Absent (g : graph.Graph) (r : Store) : Prop :=
  ∀ k : Usize, r.absent.val[k.val]? = some true →
    ∃ ns, Row r k ns ∧ ∀ n ∈ ns, ∀ i, declared g i n = none

structure Storage (g : graph.Graph) (d : Network) (root : Part) (r : Store) (xs : List Part) : Prop where
  ok : Aligned r.places
  size : r.places.entries.val.length ≤ xs.length
  width : r.lists.val.length ≤ xs.length + 1
  zero : Row r 0#usize []
  screened : Absent g r
  source : ∀ p ∈ xs, ∃ k ns, ReadsAt r p k ns ∧ ∀ n ∈ ns, Used g d root n
  absent : ∀ p, p ∉ xs → Exact r.places (address p).1 (address p).2 none

theorem Storage.used (h : Storage g d root r xs) (there : p ∈ xs)
    (free : Free r p n) : Used g d root n := by
  obtain ⟨k,ns,read,src⟩ := h.source p there
  exact src _ ((read.free h.ok).mp free)

end RustM4.HostRules.Regions
