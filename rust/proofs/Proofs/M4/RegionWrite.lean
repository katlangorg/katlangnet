import Proofs.M4.RegionBelow

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

def save (p : Part) (t : Store) (w : Meter) (k : Usize) : Result (Store × Meter) := do
  if k != 0#usize then
    let (a,b) ← preflight.Part.key p
    let (_,i) ← scope.Index.insert t.places a b k
    .ok ({t with places := i},w)
  else .ok (t,w)

structure Wrote (r t : Store) (p : Part) (k : Usize) : Prop where
  ok : Aligned t.places
  size : t.places.entries.val.length ≤ r.places.entries.val.length + 1
  lists : t.lists = r.lists
  flags : t.absent = r.absent
  current : ∃ o, Exact t.places (address p).1 (address p).2 o ∧ o.getD 0#usize = k
  other : ∀ q, q ≠ p → ∀ o, Exact r.places (address q).1 (address q).2 o →
    Exact t.places (address q).1 (address q).2 o

theorem write (ok : Aligned r.places) (new : Exact r.places (address p).1 (address p).2 none)
    (room : r.places.entries.val.length < Usize.max) (k : Usize) (w : Meter) :
    ∃ t, save p r w k = .ok (t,w) ∧ Wrote r t p k := by
  by_cases zero : k = 0#usize
  · subst k
    exact ⟨r,by simp [save],ok,by omega,rfl,rfl,⟨none,new,rfl⟩,fun _ _ _ a => a⟩
  obtain ⟨b,i,put,held,novel,more⟩ :=
    Ownership.insert ok (address p).1 (address p).2 k room
  have yes : b = true := novel.mpr (by rintro ⟨v,hit⟩; cases (new v).mpr hit)
  subst b
  simp only [↓reduceIte] at more
  refine ⟨{r with places := i},?_,held,by simp [more.1],rfl,rfl,⟨some k,?_,rfl⟩,?_⟩
  · cases pair : address p with
    | mk a b =>
      rw [pair] at put
      simp [save,zero,key,pair,put]
  · intro j
    rw [more.2]
    constructor
    · intro eq
      exact .inr ⟨rfl,rfl,(Option.some.inj eq).symm⟩
    rintro (hit|⟨_,_,rfl⟩)
    · cases (new j).mpr hit
    rfl
  · intro q ne o old v
    rw [more.2,old]
    exact ⟨.inl,fun choice => choice.elim id fun ⟨a,b,_⟩ =>
      (ne (Structural.injective (Prod.ext a b))).elim⟩

def Includes (g : graph.Graph) (d : Network) (r : Store) (p : Part) : Prop :=
  Relevant g p → ∀ n, Input g d r p n → Free r p n ∨ Hidden g (level p) n

structure Recorded (g : graph.Graph) (d : Network) (root : Part) (r : Store)
    (xs : List Part) (m : Meter) : Prop where
  storage : Storage g d root r xs
  closed : ∀ q ∈ xs, ∀ e ∈ d.children q, e.part ∈ xs
  sound : m.failure = none → ∀ q ∈ xs, ∀ n, Free r q n → External g d n q
  covers : m.failure = none → ∀ q ∈ xs, Includes g d r q

theorem Recorded.step (before : Recorded g d root r xs m)
    (new : p ∉ xs) (all : ∀ e ∈ d.children p, e.part ∈ xs) {k a w t}
    (found : Collected g d root r p m k a w) (put : Wrote a t p k) :
    Recorded g d root t (xs ++ [p]) w := by
  obtain ⟨out,entry,source,included,backward⟩ := found.result
  have keep {i ns} (h : Row r i ns) : Row t i ns := by
    obtain ⟨v,read,content⟩ := found.keeps h
    exact ⟨v,by rw [put.lists]; exact read,content⟩
  have back {q : Part} (mem : q ∈ xs) {i ns} (h : ReadsAt r q i ns) : ReadsAt t q i ns := by
    obtain ⟨⟨o,read,val⟩,link⟩ := h
    have ne : q ≠ p := fun eq => new (eq ▸ mem)
    exact ⟨⟨o,put.other q ne _ (by rw [found.same]; exact read),val⟩,keep link⟩
  have stable {q : Part} (mem : q ∈ xs) (n : graph.Name) : Free t q n ↔ Free r q n := by
    obtain ⟨_,_,read,_⟩ := before.storage.source q mem
    exact ((back mem read).free put.ok).trans (read.free before.storage.ok).symm
  have here : ReadsAt t p k out := by
    obtain ⟨v,read,eq⟩ := entry
    exact ⟨put.current,v,by rw [put.lists]; exact read,eq⟩
  refine ⟨⟨put.ok,?_,?_,keep before.storage.zero,?_,?_,?_⟩,?_,?_,?_⟩
  · have := put.size
    rw [found.same] at this
    simp only [List.length_append,List.length_singleton]
    exact this.trans (Nat.add_le_add_right before.storage.size _)
  · rw [put.lists,List.length_append,List.length_singleton]
    have := found.size
    have := before.storage.width
    omega
  · intro i hit
    rw [put.flags,found.flags] at hit
    obtain ⟨ns,here,miss⟩ := before.storage.screened i hit
    exact ⟨ns,keep here,miss⟩
  · intro q mem
    rcases List.mem_append.mp mem with prior|last
    · obtain ⟨i,ns,read,src⟩ := before.storage.source q prior
      exact ⟨i,ns,back prior read,src⟩
    cases List.mem_singleton.mp last
    exact ⟨k,out,here,source⟩
  · intro q absent
    simp only [List.mem_append,List.mem_singleton,not_or] at absent
    apply put.other q absent.2
    rw [found.same]
    exact before.storage.absent q absent.1
  · intro q mem e edge
    apply List.mem_append.mpr
    left
    rcases List.mem_append.mp mem with prior|last
    · exact before.closed q prior e edge
    cases List.mem_singleton.mp last
    exact all e edge
  · intro clean q mem n used
    have old := before.sound (found.bills.clean clean)
    rcases List.mem_append.mp mem with prior|last
    · exact old q prior n ((stable prior n).mp used)
    cases List.mem_singleton.mp last
    obtain ⟨rel,visible,source⟩ := backward clean n ((here.free put.ok).mp used)
    rcases source with own|⟨e,edge,below⟩
    · exact .direct rel visible own
    exact .childHead rel visible edge (old _ (all _ edge) _ below)
  intro clean q mem rel n use
  have child {es : List Arc} (all : ∀ e ∈ es, e.part ∈ xs) :
      (∃ e ∈ es, Free t e.part n) → ∃ e ∈ es, Free r e.part n := by
    rintro ⟨e,edge,hit⟩
    exact ⟨e,edge,(stable (all e edge) n).mp hit⟩
  rcases List.mem_append.mp mem with old|last
  · have earlier := before.covers (found.bills.clean clean) q old rel n
      (use.imp_right (child (before.closed q old)))
    exact earlier.imp_left (stable old n).mpr
  cases List.mem_singleton.mp last
  exact (included clean rel n (use.imp_right (child all))).imp_left (here.free put.ok).mpr

end RustM4.HostRules.Regions
