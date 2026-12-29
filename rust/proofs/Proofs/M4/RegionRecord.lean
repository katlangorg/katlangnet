import Proofs.M4.RegionScreen

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

private theorem finish (before : Recorded g d root r xs m)
    (room : xs.length < Usize.max) (new : p ∉ xs) (all : ∀ e ∈ d.children p, e.part ∈ xs)
    {k a w} (found : Collected g d root r p m k a w) :
    ∃ t, save p a w k = .ok (t,w) ∧ Recorded g d root t (xs ++ [p]) w := by
  obtain ⟨t,run,ok⟩ := write (r := a) (by rw [found.same]; exact before.storage.ok)
    (p := p) (by rw [found.same]; exact before.storage.absent p new)
    (by rw [found.same]; exact lt_of_le_of_lt before.storage.size room) k w
  exact ⟨t,run,before.step new all found ok⟩

theorem collect (table : Table g d) (sv : Surveyed g d root s)
    {links : Aliases} (tracked : Tracks g links) (here : OpenAt d root p)
    (before : Recorded g d root r xs m) (short : xs.length ≤ d.nodes.length)
    (new : p ∉ xs) (all : ∀ e ∈ d.children p, e.part ∈ xs) :
    ∃ t w, admission.regions.Regions.record r g s links p m = .ok (t,w) ∧
      Advances m w ∧ Recorded g d root t (xs ++ [p]) w := by
  have room : xs.length < Usize.max := by have := table.space.parts; omega
  have skip (no : ¬Relevant g p) : Collected g d root r p m 0#usize r m :=
    .zero before.storage (.refl _) fun _ yes => (no yes).elim
  rw [admission.regions.Regions.record.eq_def]
  cases p
  case Body i =>
    obtain ⟨a,_,_,get,_⟩ := body_below (keep := fun _ => false) table here.1 [] none
    have read := (Admit.body_iff ..).mpr get
    cases stamp : a.module with
    | some id =>
      have blocked := skip (by simp [Relevant,rooted,get,stamp])
      obtain ⟨t,run,final⟩ := finish before room new all blocked
      refine ⟨t,m,?_,blocked.bills,final⟩
      simp only [read,bind_ok,stamp,core.option.Option.is_some,Option.isSome_some,
        ↓reduceIte,uncurry_apply_pair]
      exact run
    | none =>
      obtain ⟨k,u,w,filled,ok⟩ := union table sv tracked here (by simp [Relevant,rooted,get,stamp]) before.storage short all m
      obtain ⟨t,run,final⟩ := finish before room new all ok
      refine ⟨t,w,?_,ok.bills,final⟩
      simp only [read,bind_ok,stamp,core.option.Option.is_some,Option.isSome_none,
        Bool.false_eq_true,↓reduceIte,filled,uncurry_apply_pair]
      exact run
  case Level =>
    have blocked := skip (by simp [Relevant])
    obtain ⟨t,run,final⟩ := finish before room new all blocked
    refine ⟨t,m,?_,blocked.bills,final⟩
    rw [bind_ok,uncurry_apply_pair,uncurry_apply_pair]
    exact run
  all_goals
    obtain ⟨k,u,w,filled,ok⟩ :=
      below table sv tracked here (by simp) (by simp [Relevant]) before.storage short all m
    obtain ⟨t,run,final⟩ := finish before room new all ok
    refine ⟨t,w,?_,ok.bills,final⟩
    simp only [filled,bind_ok,uncurry_apply_pair]
    exact run

private def scan_order (g : graph.Graph) (s : Order) (links : Aliases) (it : Iter Part) (m : Meter) (r : Store) :=
  admission.regions.Regions.new_loop it g s.before s.after s.duplicate s.members s.repeated
    s.heads s.active s.shared s.identities m r links

private theorem next_part {ys : List Part} (h : Admit.Walk.Finishes d (xs ++ p::ys)) :
    ∀ e ∈ d.children p, e.part ∈ xs := by
  induction ys using List.reverseRecOn with
  | nil => exact h.last
  | append_singleton ys a ih =>
    rw [←List.cons_append,←List.append_assoc] at h
    generalize eq : (xs ++ p::ys) ++ [a] = zs at h
    cases h with
    | start => simp at eq
    | next prev _ =>
      obtain ⟨rfl,_⟩ := List.append_inj' eq rfl
      exact ih prev

private theorem loop (table : Table g d) (sv : Surveyed g d root s)
    {links : Aliases} (tracked : Tracks g links)
    (all : s.after.val ⊆ d.nodes) (one : s.after.val.Nodup)
    {ys : List Part} (order : s.after.val = xs ++ ys)
    {it : Iter Part} (tail : Rest it ys) (before : Recorded g d root r xs m) :
    ∃ t w, scan_order g s links it m r = .ok (t,w) ∧ Advances m w ∧ Recorded g d root t s.after.val w := by
  induction ys generalizing it r xs m with
  | nil =>
    exact ⟨r,m,by rw [scan_order,admission.regions.Regions.new_loop,exhausted tail,bind_ok];rfl,
      .refl _,by simpa [order] using before⟩
  | cons p ys ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have there : p ∈ s.after.val := by simp [order]
    have here : OpenAt d root p := ⟨all there,(sv.reached p).mp there⟩
    have short := one.length_le_of_subset all
    rw [order,List.length_append,List.length_cons] at short
    have new : p ∉ xs := by
      have disj := (List.nodup_append.mp (order ▸ one : (xs ++ p::ys).Nodup)).2.2
      exact fun mem => disj p mem p List.mem_cons_self rfl
    have ready := next_part (order ▸ sv.finished : Admit.Walk.Finishes d (xs ++ p::ys))
    obtain ⟨u,b,first,adv,recorded⟩ := collect table sv tracked here before (by omega) new ready
    obtain ⟨t,w,run,more,final⟩ := ih (xs := xs ++ [p]) (by simpa using order) rest recorded
    refine ⟨t,w,?_,adv.trans more,final⟩
    unfold scan_order at run ⊢
    rw [admission.regions.Regions.new_loop,get,bind_ok]
    cases s
    simp [first,run]

theorem build (table : Table g d) (sv : Surveyed g d root s)
    (all : s.after.val ⊆ d.nodes) (one : s.after.val.Nodup) (m : Meter) :
    ∃ r w, admission.regions.Regions.new g s m = .ok (r,w) ∧ Advances m w ∧
      Recorded g d root r s.after.val w := by
  obtain ⟨links,index,tracked⟩ := alias_names g
  obtain ⟨ix,make,ok,len,absent⟩ := empty Usize
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new (alloc.vec.Vec graph.Name))
    (alloc.vec.Vec.new _) (by simp;have := RustM2.room;omega)
  have init : Recorded g d root ⟨v,ix,alloc.vec.Vec.new _⟩ [] m :=
    ⟨⟨ok,by simp [len],by simp [eq],⟨alloc.vec.Vec.new _,by simp [eq],by simp⟩,
      by simp [Absent],by simp,fun _ _ => absent _ _⟩,by simp,by simp,by simp⟩
  have rest : Rest ⟨alloc.vec.Vec.deref s.after,0⟩ s.after.val := by simp [Rest]
  obtain ⟨r,w,run,adv,ready⟩ := loop table sv tracked all one (by simp) rest init
  obtain ⟨t,check,record⟩ := screen ready
  refine ⟨t,w,?_,adv,record⟩
  unfold scan_order at run
  simp only [admission.regions.Regions.new,make,push,index,core.slice.Slice.iter,
    bind_ok,run,uncurry_apply_pair]
  exact check

end RustM4.HostRules.Regions
