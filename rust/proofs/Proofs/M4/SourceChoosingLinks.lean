import Proofs.M4.SourceChoosingGroups

/-! The groups of a unit with the links between them. A read links at most two
groups, in both directions. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

abbrev Part := signature.regions.Part
abbrev Regions := signature.regions.Regions
abbrev Region := signature.regions.Region
abbrev Partition := signature.components.Partition

/-- The parts of a unit, one for each of its `n` groups. `S` and `T` bound the links. -/
structure Linked (n : Nat) (v : alloc.vec.Vec Part) (S T : Nat) : Prop where
  size : v.val.length = n
  below : ∀ p ∈ v.val, ∀ x ∈ p.below.val, x.val < n
  above : ∀ p ∈ v.val, ∀ x ∈ p.above.val, x.val < n
  lower : (v.val.map fun p => p.below.val.length).sum ≤ S
  upper : (v.val.map fun p => p.above.val.length).sum ≤ T

variable {n S T : Nat} {r : Regions} {v : alloc.vec.Vec Part} {i : Usize} {p : Part}

theorem Linked.mono {S' T' : Nat} (h : Linked n v S T) (s : S ≤ S') (t : T ≤ T') : Linked n v S' T' :=
  ⟨h.size,h.below,h.above,h.lower.trans s,h.upper.trans t⟩

theorem part_runs (h : Linked n r.parts S T) (low : i.val < n) :
    signature.regions.Regions.at r i ⦃ p => r.parts.val[i.val]? = some p ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, r.parts.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (h.size ▸ low)⟩
  exact returns (x := x) (by simp [signature.regions.Regions.at,fetch,deref_val,read]) read

theorem alter_runs (h : Linked n r.parts S T) (low : i.val < n) :
    signature.regions.Regions.edit r i ⦃ p back => r.parts.val[i.val]? = some p ∧
      ∀ q, back q = {r with parts := RustM3.write r.parts i q} ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, r.parts.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (h.size ▸ low)⟩
  unfold signature.regions.Regions.edit
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,read]
  exact returns rfl ⟨rfl,fun q => rfl⟩

/-- A part may be replaced. Its links count for the sums. -/
theorem Linked.write (h : Linked n v S T) (read : v.val[i.val]? = some p) (q : Part)
    (below : ∀ x ∈ q.below.val, x.val < n) (above : ∀ x ∈ q.above.val, x.val < n) {S' T' : Nat}
    (s : S + q.below.val.length ≤ S' + p.below.val.length)
    (t : T + q.above.val.length ≤ T' + p.above.val.length) : Linked n (RustM3.write v i q) S' T' := by
  have one := replaced (fun p : Part => p.below.val.length) v.val i.val read (d := q)
  have two := replaced (fun p : Part => p.above.val.length) v.val i.val read (d := q)
  have lower := h.lower
  have upper := h.upper
  refine ⟨by simpa [RustM3.write_val] using h.size,?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using hx) with old | rfl
    · exact h.below x old
    · exact below
  · intro x hx
    rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using hx) with old | rfl
    · exact h.above x old
    · exact above
  · simp only [RustM3.write_val]; omega
  · simp only [RustM3.write_val]; omega

/-- The links stay when only the marks of a part change. -/
theorem Linked.mark (h : Linked n v S T) (read : v.val[i.val]? = some p) (q : Part) (below : q.below = p.below)
    (above : q.above = p.above) : Linked n (RustM3.write v i q) S T := by
  have mem := List.mem_of_getElem? read
  exact h.write read q (by rw [below]; exact h.below p mem) (by rw [above]; exact h.above p mem)
    (by rw [below]) (by rw [above])

theorem parent_runs {ks : List Key} {g : Partition} (h : Parted ks g) (k : Key) :
    signature.components.Partition.parent g k ⦃ o => ∀ i, o = some i → i.val < g.groups.val.length ⦄ := by
  unfold signature.components.Partition.parent
  obtain ⟨o,run,exact⟩ := indexed h.owners k 0#usize
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl (by simp)
  | some x => exact returns rfl (fun i eq => by cases eq; exact h.known k x ((exact x).mp rfl))

theorem link_runs {ks : List Key} {g : Partition} (h : Parted ks g) (l : Linked g.groups.val.length r.parts S T)
    (s : S < Usize.max) (t : T < Usize.max) {a : Usize} (low : a.val < g.groups.val.length) (k : Key) :
    signature.regions.Regions.edge r g a k ⦃ z => ∃ v, z = {r with parts := v} ∧
      Linked g.groups.val.length v (S+1) (T+1) ⦄ := by
  unfold signature.regions.Regions.edge
  step with parent_runs h k as ⟨o,inside⟩
  cases o with
  | none => exact returns rfl ⟨r.parts,rfl,l.mono (by omega) (by omega)⟩
  | some b =>
    have here := inside b rfl
    dsimp only
    split
    · step with alter_runs l low as ⟨p,back,read,writes⟩
      have mem := List.mem_of_getElem? read
      have part := member_le (fun p : Part => p.below.val.length) mem
      have lower := l.lower
      obtain ⟨w,push,grown⟩ := RustM2.push p.below b (by omega)
      simp only [push,bind_ok,writes]
      have l1 : Linked g.groups.val.length (RustM3.write r.parts a {p with below := w}) (S+1) T := by
        refine l.write read {p with below := w} ?_ (l.above p mem) (by simp [grown]; omega) (by simp)
        intro x hx
        simp only [grown,List.mem_append,List.mem_singleton] at hx
        rcases hx with old | rfl
        · exact l.below p mem x old
        · exact here
      step with alter_runs (r := {r with parts := RustM3.write r.parts a {p with below := w}}) l1 here
        as ⟨p1,back1,read1,writes1⟩
      have mem1 := List.mem_of_getElem? read1
      have part1 := member_le (fun p : Part => p.above.val.length) mem1
      have upper := l1.upper
      obtain ⟨w1,push1,grown1⟩ := RustM2.push p1.above a (by omega)
      simp only [push1,bind_ok,writes1]
      refine returns rfl ⟨_,rfl,l1.write read1 {p1 with above := w1} (l1.below p1 mem1) ?_ (by simp)
        (by simp [grown1]; omega)⟩
      intro x hx
      simp only [grown1,List.mem_append,List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact l1.above p1 mem1 x old
      · exact low
    · exact returns rfl ⟨r.parts,rfl,l.mono (by omega) (by omega)⟩

theorem registered_loop_runs {ks : List Key} {g : Partition} (h : Parted ks g) {a : Usize}
    (low : a.val < g.groups.val.length) : ∀ (rs : List signature.Read) (it : Iter signature.Read) (r : Regions)
      (S T : Nat), Rest it rs → Linked g.groups.val.length r.parts S T → S + 2 * rs.length ≤ Usize.max →
      T + 2 * rs.length ≤ Usize.max →
      signature.regions.Regions.register_loop it r g a ⦃ z => ∃ v, z = {r with parts := v} ∧
        Linked g.groups.val.length v (S + 2 * rs.length) (T + 2 * rs.length) ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it r S T rest l s t
    rw [signature.regions.Regions.register_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨r.parts,rfl,by simpa using l⟩
  | cons x rs ih =>
    intro it r S T rest l s t
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at s t ⊢
    have onward : ∀ v : alloc.vec.Vec Part, Linked g.groups.val.length v (S+2) (T+2) →
        signature.regions.Regions.register_loop it' {r with parts := v} g a ⦃ z => ∃ v, z = {r with parts := v} ∧
          Linked g.groups.val.length v (S + 2 * (rs.length + 1)) (T + 2 * (rs.length + 1)) ⦄ := by
      intro v l'
      refine WP.spec_mono (ih it' {r with parts := v} (S+2) (T+2) rest' l' (by omega) (by omega)) ?_
      rintro z ⟨w,rfl,l2⟩
      exact ⟨w,rfl,l2.mono (by omega) (by omega)⟩
    rw [signature.regions.Regions.register_loop.eq_def,next,bind_ok]
    have first : (match x.target with
        | .Equation dest => signature.regions.Regions.edge r g a dest
        | .External _ => Result.ok r) ⦃ z => ∃ v, z = {r with parts := v} ∧
          Linked g.groups.val.length v (S+1) (T+1) ⦄ := by
      split
      · exact link_runs h l (by omega) (by omega) low _
      · exact returns rfl ⟨r.parts,rfl,l.mono (by omega) (by omega)⟩
    step with first as ⟨z,v,eq,l1⟩
    subst eq
    split
    · exact onward v (l1.mono (by omega) (by omega))
    · rename_i k _
      step with link_runs (r := {r with parts := v}) h l1 (by omega) (by omega) low k as ⟨z,v',eq,l2⟩
      subst eq
      exact onward v' l2

theorem registered_runs {g : graph.Graph} {y : signature.System} (fits : Fit g y) {ks : List Key} {q : Partition}
    (h : Parted ks q) {k : Key} (low : k.val < y.equations.val.length) {S : Nat}
    (l : Linked q.groups.val.length r.parts S S) (room : S + 2 * toll y [k] ≤ Usize.max) :
    signature.regions.Regions.register r y q k ⦃ z => ∃ v, z = {r with parts := v} ∧
      Linked q.groups.val.length v (S + 2 * toll y [k]) (S + 2 * toll y [k]) ⦄ := by
  unfold signature.regions.Regions.register
  step with parent_runs h k as ⟨o,inside⟩
  cases o with
  | none => exact returns rfl ⟨r.parts,rfl,l.mono (by omega) (by omega)⟩
  | some a =>
    dsimp only
    step with equation_fit fits low as ⟨e,read,_,_,_⟩
    have size : toll y [k] = e.reads.val.length := by simp [toll,read]
    rw [size] at room ⊢
    simp only [core.slice.Slice.iter,bind_ok]
    exact registered_loop_runs h (inside a rfl) e.reads.val ⟨alloc.vec.Vec.deref e.reads,0⟩ r S S
      (by simpa using rest_start (alloc.vec.Vec.deref e.reads)) l room room

theorem toll_append (y : signature.System) (xs ys : List Key) : toll y (xs ++ ys) = toll y xs + toll y ys := by
  simp [toll]

theorem members_linked {g : graph.Graph} {y : signature.System} (fits : Fit g y) {ks : List Key} {q : Partition}
    (h : Parted ks q) : ∀ (xs : List Key) (it : Iter Key) (r : Regions) (S : Nat), Rest it xs →
      (∀ k ∈ xs, k.val < y.equations.val.length) → Linked q.groups.val.length r.parts S S →
      S + 2 * toll y xs ≤ Usize.max →
      signature.regions.Regions.new_loop1_loop0 it q.groups q.owners y r ⦃ z => ∃ v, z = {r with parts := v} ∧
        Linked q.groups.val.length v (S + 2 * toll y xs) (S + 2 * toll y xs) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it r S rest low l room
    rw [signature.regions.Regions.new_loop1_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨r.parts,rfl,by simpa [toll] using l⟩
  | cons x xs ih =>
    intro it r S rest low l room
    obtain ⟨it',next,rest'⟩ := more rest
    have split : toll y (x::xs) = toll y [x] + toll y xs := toll_append y [x] xs
    rw [split] at room ⊢
    rw [signature.regions.Regions.new_loop1_loop0.eq_def,next,bind_ok]
    step with registered_runs (q := {groups := q.groups, owners := q.owners}) fits h (low x (by simp)) l (by omega)
      as ⟨z,v,eq,l1⟩
    subst eq
    refine WP.spec_mono (ih it' {r with parts := v} _ rest' (fun k hk => low k (by simp [hk])) l1 (by omega)) ?_
    rintro z ⟨w,rfl,l2⟩
    exact ⟨w,rfl,l2.mono (by omega) (by omega)⟩

/-- The keys of all groups. -/
def joined (gs : List (alloc.vec.Vec Key)) : List Key := (gs.map fun v => v.val).flatten

theorem all_linked {g : graph.Graph} {y : signature.System} (fits : Fit g y) {ks : List Key} {q : Partition}
    (h : Parted ks q) : ∀ (gs : List (alloc.vec.Vec Key)) (it : Iter (alloc.vec.Vec Key)) (r : Regions) (S : Nat),
      Rest it gs → (∀ v ∈ gs, ∀ k ∈ v.val, k.val < y.equations.val.length) →
      Linked q.groups.val.length r.parts S S → S + 2 * toll y (joined gs) ≤ Usize.max →
      signature.regions.Regions.new_loop1 it q.groups q.owners y r ⦃ z => ∃ v, z = {r with parts := v} ∧
        Linked q.groups.val.length v (S + 2 * toll y (joined gs)) (S + 2 * toll y (joined gs)) ⦄ := by
  intro gs
  induction gs with
  | nil =>
    intro it r S rest low l room
    rw [signature.regions.Regions.new_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨r.parts,rfl,by simpa [toll,joined] using l⟩
  | cons x gs ih =>
    intro it r S rest low l room
    obtain ⟨it',next,rest'⟩ := more rest
    have split : toll y (joined (x::gs)) = toll y x.val + toll y (joined gs) := toll_append y x.val (joined gs)
    rw [split] at room ⊢
    rw [signature.regions.Regions.new_loop1.eq_def,next,bind_ok]
    simp only [core.slice.Slice.iter,bind_ok]
    step with members_linked fits h x.val ⟨alloc.vec.Vec.deref x,0⟩ r S
      (by simpa using rest_start (alloc.vec.Vec.deref x)) (low x (by simp)) l (by omega) as ⟨z,v,eq,l1⟩
    subst eq
    refine WP.spec_mono (ih it' {r with parts := v} _ rest' (fun v hv => low v (by simp [hv])) l1 (by omega)) ?_
    rintro z ⟨w,rfl,l2⟩
    exact ⟨w,rfl,l2.mono (by omega) (by omega)⟩

theorem blank_parts_run : ∀ (gs : List (alloc.vec.Vec Key)) (it : Iter (alloc.vec.Vec Key))
    (v : alloc.vec.Vec Part), Rest it gs → v.val.length + gs.length ≤ Usize.max →
      (∀ p ∈ v.val, p.below.val = [] ∧ p.above.val = []) →
      signature.regions.Regions.new_loop0 it v ⦃ w => w.val.length = v.val.length + gs.length ∧
        ∀ p ∈ w.val, p.below.val = [] ∧ p.above.val = [] ⦄ := by
  intro gs
  induction gs with
  | nil =>
    intro it v rest room blank
    rw [signature.regions.Regions.new_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,blank⟩
  | cons x gs ih =>
    intro it v rest room blank
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.regions.Regions.new_loop0.eq_def,next,bind_ok]
    obtain ⟨w,push,grown⟩ := RustM2.push v
      (⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,none,.Selected false⟩ : Part) (by omega)
    simp only [push,bind_ok]
    refine WP.spec_mono (ih it' w rest' (by rw [grown]; simp; omega) ?_) ?_
    · intro p hp
      rw [grown] at hp
      rcases List.mem_append.mp hp with old | new
      · exact blank p old
      · simp only [List.mem_singleton] at new
        rw [new]; exact ⟨rfl,rfl⟩
    · rintro z ⟨size,empty⟩
      rw [grown] at size
      exact ⟨by simp at size; omega,empty⟩

/-- Every read links its groups. -/
theorem linked_new_runs {g : graph.Graph} {y : signature.System} (fits : Fit g y) {ks : List Key} (once : ks.Nodup)
    (low : ∀ k ∈ ks, k.val < y.equations.val.length) {q : Partition} (h : Parted ks q)
    (room : 2 * reads y ≤ Usize.max) :
    signature.regions.Regions.new q y ⦃ r => Linked q.groups.val.length r.parts (2 * reads y) (2 * reads y) ∧
      r.entries.val = [] ∧ r.failed = false ⦄ := by
  have small := q.groups.property
  have inside : ∀ k ∈ joined q.groups.val, k.val < y.equations.val.length := by
    intro k hk
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hk
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact low k (h.member hv k mem)
  have few : toll y (joined q.groups.val) ≤ reads y := toll_le (h.once once) inside
  unfold signature.regions.Regions.new
  simp only [core.slice.Slice.iter,bind_ok]
  step with blank_parts_run q.groups.val ⟨alloc.vec.Vec.deref q.groups,0⟩ (alloc.vec.Vec.new _)
    (by simpa using rest_start (alloc.vec.Vec.deref q.groups)) (by simp) (by simp) as ⟨v,size,blank⟩
  have start : Linked q.groups.val.length v 0 0 := by
    refine ⟨by simpa using size,?_,?_,?_,?_⟩
    · intro p hp x hx; rw [(blank p hp).1] at hx; simp at hx
    · intro p hp x hx; rw [(blank p hp).2] at hx; simp at hx
    · rw [List.map_congr_left (g := fun _ => 0) (fun p hp => by rw [(blank p hp).1]; rfl)]; simp
    · rw [List.map_congr_left (g := fun _ => 0) (fun p hp => by rw [(blank p hp).2]; rfl)]; simp
  refine WP.spec_mono (all_linked fits h q.groups.val ⟨alloc.vec.Vec.deref q.groups,0⟩
    {parts := v, entries := alloc.vec.Vec.new Region, failed := false} 0
    (by simpa using rest_start (alloc.vec.Vec.deref q.groups))
    (fun v hv k hk => low k (h.member hv k hk)) start (by omega)) ?_
  rintro z ⟨w,rfl,l⟩
  exact ⟨l.mono (by omega) (by omega),by simp,rfl⟩

theorem blocked_loop_runs (l : Linked n r.parts S T) {p : Part}
    (read : r.parts.val[i.val]? = some p) : ∀ (xs : List Usize) (j : Usize), p.below.val.drop j.val = xs →
      signature.regions.Regions.blocked_loop r i j ⦃ _b => True ⦄ := by
  have here : signature.regions.Regions.at r i = .ok p := by
    simp [signature.regions.Regions.at,fetch,deref_val,read]
  intro xs
  induction xs with
  | nil =>
    intro j rest
    rw [signature.regions.Regions.blocked_loop.eq_def,here,bind_ok]
    have : p.below.val[j.val]? = none := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    simp only [deref_val,fetch,this,bind_ok]
    exact returns rfl trivial
  | cons x xs ih =>
    intro j rest
    rw [signature.regions.Regions.blocked_loop.eq_def,here,bind_ok]
    have at_j : p.below.val[j.val]? = some x := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less p.below.property
    simp only [deref_val,fetch,at_j,bind_ok,lift]
    step with part_runs l (l.below p (List.mem_of_getElem? read) x (List.mem_of_getElem? at_j)) as ⟨p1,_⟩
    have again := ih (core.num.Usize.saturating_add j 1#usize) (by rw [next,←List.tail_drop,rest]; rfl)
    cases p1.outcome with
    | Selected b => simpa only [bind_ok,ite_true] using again
    | Refused a b => simp only [bind_ok,Bool.false_eq_true,ite_false]; exact returns rfl trivial
    | Blocked b => simp only [bind_ok,Bool.false_eq_true,ite_false]; exact returns rfl trivial

theorem blocked_runs (l : Linked n r.parts S T) (low : i.val < n) :
    signature.regions.Regions.blocked r i ⦃ _b => True ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, r.parts.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (l.size ▸ low)⟩
  exact blocked_loop_runs l read _ 0#usize rfl

/-- A result is stored in its part. -/
theorem mark_runs (l : Linked n r.parts S T) (low : i.val < n) (o : signature.regions.Local) :
    signature.regions.Regions.mark r i o ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ⦄ := by
  unfold signature.regions.Regions.mark
  step with alter_runs l low as ⟨p,back,read,writes⟩
  have l1 := l.mark read {p with outcome := o} rfl rfl
  have again : (do
      let (p1,back1) ← signature.regions.Regions.edit
        {r with parts := RustM3.write r.parts i {p with outcome := o}, failed := true} i
      Result.ok (back1 {p1 with included := true})) ⦃ z => Linked n z.parts S T ∧ z.entries = r.entries ⦄ := by
    step with alter_runs (r := {r with parts := RustM3.write r.parts i {p with outcome := o}, failed := true}) l1 low
      as ⟨p1,back1,read1,writes1⟩
    have last := l1.mark read1 {p1 with included := true} rfl rfl
    rw [writes1]
    exact ⟨last,rfl⟩
  cases o with
  | Selected b =>
    simp only [bind_ok,uncurry_apply_pair,writes,ite_true]
    exact returns rfl ⟨l1,rfl⟩
  | Refused a b => simpa only [bind_ok,uncurry_apply_pair,writes,Bool.false_eq_true,ite_false] using again
  | Blocked b => simpa only [bind_ok,uncurry_apply_pair,writes,Bool.false_eq_true,ite_false] using again

end RustM4.Configured.SourceChoosing
