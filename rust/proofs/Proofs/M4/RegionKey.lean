import Proofs.M4.HostWalk

/-! A reused validation is keyed by the first enclosing level able to
answer a free head. The initial part of a path that cannot supply any
such head does not distinguish visits. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph Regions
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {s : Order} {root q : Part}
    {v z : Validation} {k : Usize} {p path : Path} {m w : Meter}
    {c t : catalog.Catalog} {b b' : Bool}

theorem first_from_graph (table : Table g d) (here : root ∈ d.nodes)
    (survey : admission.order.declarations g root = .ok s)
    {start ready : Meter}
    (made : admission.regions.Regions.new g s start = .ok (v.regions,ready))
    (ok : ready.failure = none)
    (memo : Memo v.visited v.clock) (live : v.clock.failure = none)
    (reached : Reached d root q)
    (supplied : ∀ i ∈ p, Submitted g d root i)
    (code : Coded v.chains.slots.val k p) :
    ∃ b t w, admission.validation.Validation.first v s q k =
      .ok (b,{v with visited := t,clock := w}) ∧ Lookup g d root v q p b t w := by
  obtain ⟨_,actual,seq,sv⟩ := Admit.Walk.survey table here
  cases Result.ok_injective (actual.symm.trans survey)
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have dup := (seq.same xs tour).nodup_iff.mp one
  obtain ⟨_,_,call,_,record⟩ := build table sv (surveyed_nodes table here sv) dup start
  cases Result.ok_injective (call.symm.trans made)
  exact first sv record.storage memo live reached
    (fun _ => record.exactly ok ((sv.reached q).mpr reached))
    (fun i hit => sv.names i (supplied i hit)) code

/-- Two directions for a shared part, with no supplied region number. -/
theorem Lookup.hit_iff (h : Lookup g d root v q p b t w) (ok : w.failure = none)
    (unique : Contexts v.chains) (shared : Multiple d root q) :
    b = false ↔ ∃ r suffix, Coded v.chains.slots.val r suffix ∧
      Cut g (fun n => External g d n q) p suffix ∧ Visited v.visited q r := by
  obtain ⟨k,_,noted,used⟩ := h.answer ok
  obtain ⟨path,code,cut⟩ := used shared
  constructor
  · intro reuse
    exact ⟨k,path,code,cut,(noted.hit.mp reuse).2⟩
  rintro ⟨r,suffix,other,goal,old⟩
  cases cut.only goal
  cases unique.number code other
  exact noted.hit.mpr ⟨.inl shared,old⟩

private theorem skipped {reads : graph.Name → Prop} {prefixPath suffix : Path}
    (no : ∀ i ∈ prefixPath, ∀ n, reads n → declared g i n = none) :
    Cut g reads (prefixPath ++ path) suffix ↔ Cut g reads path suffix := by
  induction prefixPath with
  | nil => rfl
  | cons i us ih =>
    have head := no i List.mem_cons_self
    have tail := ih (fun j mem => no j (List.mem_cons_of_mem _ mem))
    constructor
    · intro cut
      cases cut with
      | keep hit yes => exact (yes (head _ hit)).elim
      | drop _ rest => exact tail.mp rest
    intro cut
    exact .drop head (tail.mpr cut)

/-- Adding arbitrarily many owners on either side of a diamond does
not create another validation below it when none of them declares an
external name of that part. The intervening walk may extend both tables. -/
theorem Lookup.diamond {left right : Path}
    (a : Lookup g d root v q (left ++ path) b c m)
    (e : Lookup g d root z q (right ++ path) b' t w)
    (one : m.failure = none) (two : w.failure = none)
    (unique : Contexts z.chains) (shared : Multiple d root q)
    (old : ∀ i ∈ left, ∀ n, External g d n q → declared g i n = none)
    (next : ∀ i ∈ right, ∀ n, External g d n q → declared g i n = none)
    (levels : ∃ more, z.chains.slots.val = v.chains.slots.val ++ more)
    (saved : ∀ i, Visited c q i → Visited z.visited q i) : b' = false := by
  obtain ⟨i,_,note,used⟩ := a.answer one
  obtain ⟨suffix,code,cut⟩ := used shared
  apply (e.hit_iff two unique shared).mpr
  exact ⟨i,suffix,code.grow levels,(skipped next).mpr ((skipped old).mp cut),
    saved i ((note.saved q i).mpr (.inr ⟨.inl shared,rfl,rfl⟩))⟩

/-- Intervening visits cannot evict this entry. Once the first path
has returned, any clean lookup over a second such path is a hit. -/
theorem Calm.diamond {left right : Path} {keep : graph.Instance → Bool}
    {R : Store} {rest : List Job}
    (walk : Calm g d s keep R v z rest)
    (earlier : Saved g d root q (left ++ path) v.chains.slots.val v.visited)
    (next : Lookup g d root z q (right ++ path) b t w)
    (clear : w.failure = none) (shared : Multiple d root q)
    (a : ∀ i ∈ left, ∀ n, External g d n q → declared g i n = none)
    (e : ∀ i ∈ right, ∀ n, External g d n q → declared g i n = none) :
    b = false := by
  obtain ⟨r,suffix,code,cut,stored⟩ := earlier.grow walk.grows walk.kept shared
  exact (next.hit_iff clear walk.live.contexts shared).mpr
    ⟨r,suffix,code,(skipped e).mpr ((skipped a).mp cut),stored⟩

/-- A validation in one enclosing region cannot by itself suppress
validation in another region. -/
theorem Lookup.separate {left right : Path} {firstTail nextTail : Path}
    (a : Lookup g d root v q left b c m) (e : Lookup g d root z q right b' t w)
    (one : m.failure = none) (two : w.failure = none)
    (shared : Multiple d root q)
    (old : Cut g (fun n => External g d n q) left firstTail)
    (next : Cut g (fun n => External g d n q) right nextTail)
    (different : firstTail ≠ nextTail)
    (levels : ∃ more, z.chains.slots.val = v.chains.slots.val ++ more)
    (fresh : ∀ i, ¬ Visited v.visited q i)
    (between : ∀ i, Visited z.visited q i → Visited c q i) : b' = true := by
  obtain ⟨j,_,saved,defined⟩ := a.answer one
  obtain ⟨path,code,atFirst⟩ := defined shared
  obtain ⟨k,_,lookup,used⟩ := e.answer two
  obtain ⟨path',code',atNext⟩ := used shared
  cases b' with
  | true => rfl
  | false =>
    have hit := between k (lookup.hit.mp rfl).2
    rcases (saved.saved q k).mp hit with previous|⟨_,_,eq⟩
    · exact (fresh k previous).elim
    subst k
    exact (different ((old.only atFirst).trans
      (((code.grow levels).same code').trans (atNext.only next)))).elim

end RustM4.HostRules
