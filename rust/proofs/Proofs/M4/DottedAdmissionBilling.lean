import Proofs.M4.DottedAdmissionFuel
import Proofs.M4.DottedAdmissionHeads

/-! Charges of region construction. Even counting a repeated incoming
list at each edge is affordable here. No assumption of cache hits is
needed at this stage. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural ParentGraph Regions RustM2
open Admit.Walk (Table Surveyed)

def totalNames (z : Size) (arcs : List Arc) : Nat := (arcs.map (fun a => capacity z a.part)).sum

def work (z : Size) (d : Network) (p : Part) := 1 + totalNames z (d.children p)
def space (z : Size) (p : Part) := capacity z p / 8 + 1

def Unique (r : Store) : Prop := ∀ v ∈ r.lists.val, v.val.Nodup

variable {z : Size} {block : Bool} {s : host.Submission} {d : Network} {root p : Part}
  {m t : Meter} {r a : Store} {xs : List Part} {st : Regions.Order}
  {links : Aliases} {u v : Regions.Group}

private theorem gather_cost (h : familyChart z block s) (table : Table s.arena d)
    (here : p ∈ d.nodes) (ok : Recorded s.arena d root r xs m)
    (clean : m.failure = none) (uniq : Unique r)
    {arcs : List Arc} {i : Usize} (all : ∀ a ∈ arcs, a.part ∈ xs ∧ a.part ∈ d.nodes)
    (tail : (d.children p).drop i.val = arcs)
    {w : Meter} {joined}
    (run : admission.regions.Regions.union_loop r s.arena st p w u joined i = .ok (t,v)) :
    Costs w t (totalNames z arcs) 0 := by
  induction arcs generalizing w u joined i with
  | nil =>
    have last : (d.children p)[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    rw [admission.regions.Regions.union_loop,child (table.read _ here),last,bind_ok] at run
    cases Result.ok_injective run
    exact Costs.same _
  | cons edge es ih =>
    have gt : i.val < (d.children p).length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons gt] at tail
    obtain ⟨hd,tl⟩ := List.cons.inj tail
    have get : (d.children p)[i.val]? = some edge := by simp [gt,hd]
    obtain ⟨there,node⟩ := all edge List.mem_cons_self
    obtain ⟨k,ns,atEdge,_⟩ := ok.storage.source _ there
    obtain ⟨names,read,eq⟩ := atEdge.names ok.storage.ok
    have one : ns.Nodup := by
      obtain ⟨vec,get,content⟩ := atEdge.2
      exact content ▸ uniq _ (List.mem_of_getElem? get)
    have cap : names.val.length ≤ capacity z edge.part := by
      rw [eq]
      exact external_length h table node one
        (fun n mem => ok.sound clean _ there _ ((atEdge.free ok.storage.ok).mpr mem))
    have inc : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      RustM3.add_val _ _ (by have := table.bounded _ here; simp; omega)
    rw [admission.regions.Regions.union_loop,child (table.read _ here),get,bind_ok] at run
    simp only [atEdge.place ok.storage.ok,bind_ok] at run
    obtain ⟨⟨b,j⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    have rest := fun a ha => (all a (List.mem_cons_of_mem _ ha))
    have rem : (d.children p).drop (core.num.Usize.saturating_add i 1#usize).val = es := by
      rwa [inc]
    simp only [totalNames,List.map_cons,List.sum_cons]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,bind_ok,lift,uncurry_apply_pair] at run
      exact (ih rest rem run).more (Nat.le_add_left _ _) le_rfl
    | true =>
      simp only [↓reduceIte,read,bind_ok] at run
      obtain ⟨⟨_,_⟩,inner,next⟩ := returned run
      obtain ⟨⟨v',w'⟩,join,last⟩ := returned inner
      cases Result.ok_injective last
      simp only [uncurry_apply_pair,bind_ok,lift] at next
      exact ((join_cost join).thenPay (ih rest rem next)).more (Nat.add_le_add_right cap _) le_rfl

private theorem reserve_cost {yes : Bool} {n i : Usize} (div : n / 8#usize = Result.ok i)
    (hold : budget.Meter.allocate m (core.num.Usize.saturating_add i 1#usize) = .ok (yes,t)) :
    Costs m t 0 (n.val / 8 + 1) := by
  obtain ⟨x,eq,val⟩ := RustBinder.total (Usize.div_spec n (y := 8#usize) (by simp))
  cases Result.ok_injective (eq.symm.trans div)
  have size : i.val = n.val / 8 := by simpa using val
  have bound : n.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt n.hBounds
  have one : (1#usize).val = 1 := rfl
  have low := RustM2.room
  have h := retain hold
  rwa [RustM3.add_val _ _ (by omega),one,size] at h

structure Billed (z : Size) (d : Network) (p : Part) (m t : Meter) (a : Store) : Prop where
  debit : Costs m t (work z d p) (space z p)
  unique : Unique a

theorem Billed.idle (z : Size) (d : Network) (p : Part) (uniq : Unique r) (m : Meter) :
    Billed z d p m m r :=
  ⟨(Costs.same _).more (Nat.zero_le _) (Nat.zero_le _),uniq⟩

private theorem union_cost (h : familyChart z block s) (table : Table s.arena d)
    (sv : Surveyed s.arena d root st) (tracked : Tracks s.arena links)
    (here : OpenAt d root p) (relevant : Relevant s.arena p)
    (ok : Recorded s.arena d root r xs m) (clean : m.failure = none)
    (uniq : Unique r) (all : ∀ e ∈ d.children p, e.part ∈ xs) {k}
    (run : admission.regions.Regions.union r s.arena st links p m = .ok (k,a,t)) :
    Billed z d p m t a := by
  obtain ⟨u,make,empty,packed⟩ := Regions.fresh s.arena d root (level p)
  obtain ⟨m₁,v,read,_,named,_,first⟩ := seeded table sv tracked here packed empty m
  obtain ⟨idx,m₂,f,init,loop,_,found,step⟩ :=
    gather table sv here ok.storage named (i := 0#usize) all (by simp) (by simp) m₁
  have bill := (seed_cost read).thenPay (gather_cost h table here.1 ok clean uniq
    (arcs := d.children p) (fun e mem => ⟨all e mem,table.closed _ here.1 _ mem⟩) (by simp) loop)
  have size (live : m₂.failure = none) : f.names.val.length ≤ capacity z p := by
    refine external_length h table here.1 found.unique ?_
    intro n mem
    rcases (step live).2.2 n mem with earlier|⟨visible,e,edge,hit⟩
    · obtain ⟨own,visible⟩ := first n earlier
      exact .direct relevant visible own
    exact .childHead relevant visible edge (ok.sound clean _ (all _ edge) _ hit)
  rw [admission.regions.Regions.union.eq_def] at run
  conv at run =>
    enter [1,1]
    tactic =>
      refine Eq.trans (b := Result.ok (level p)) ?_ rfl
      cases p <;> rfl
  rw [bind_ok,make,bind_ok] at run
  conv at run =>
    lhs
    arg 1
    tactic =>
      refine Eq.trans (b := seed u s.arena st links m (level p)) ?_ rfl
      generalize level p = l
      cases l <;> rfl
  rw [read,bind_ok,uncurry_apply_pair,init,bind_ok,loop,bind_ok,uncurry_apply_pair] at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
    exact ⟨bill.more le_rfl (Nat.zero_le _),uniq⟩
  obtain ⟨i,div,run⟩ := returned run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨yes,w⟩,allocated,run⟩ := returned run
  have paid : Costs m w (work z d p) (space z p) := by
    intro x y fuel
    have room := bill x (space z p + y) (show Fuel m (1 + totalNames z (d.children p) + x)
      (0 + 0 + (space z p + y)) by simpa only [Nat.zero_add,work] using fuel)
    have fit : (alloc.vec.Vec.len f.names).val / 8 + 1 ≤ space z p := by
      rw [show (alloc.vec.Vec.len f.names).val = f.names.val.length by simp,space]
      have := size room.clean
      omega
    exact (reserve_cost div allocated) x y (room.weaken (by omega) (by omega))
  cases yes with
  | false =>
    cases Result.ok_injective run
    exact ⟨paid,uniq⟩
  | true =>
    simp only [uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨v',push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨paid,?_⟩
    intro vec mem
    simp only [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact uniq _ prev
    exact found.unique


private theorem below_cost (h : familyChart z block s) (table : Table s.arena d)
    (sv : Surveyed s.arena d root st) (tracked : Tracks s.arena links)
    (here : OpenAt d root p) (relevant : Relevant s.arena p)
    (ok : Recorded s.arena d root r xs m) (clean : m.failure = none)
    (uniq : Unique r) (all : ∀ e ∈ d.children p, e.part ∈ xs) {k}
    (run : admission.regions.Regions.below r s.arena st links p m = .ok (k,a,t)) :
    Billed z d p m t a := by
  rw [admission.regions.Regions.below] at run
  obtain ⟨⟨idx,b⟩,_,run⟩ := returned run
  cases b with
  | false =>
    cases Result.ok_injective run
    exact .idle _ _ _ uniq _
  | true => exact union_cost h table sv tracked here relevant ok clean uniq all run

private theorem after_save {k} (bill : Billed z d p m t a) {u w}
    (run : save p a t k = .ok (u,w)) : Billed z d p m w u := by
  unfold save at run
  split at run
  · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨bill.debit,bill.unique⟩
  cases Result.ok_injective run
  exact bill

theorem record_cost (h : familyChart z block s) (table : Table s.arena d)
    (sv : Surveyed s.arena d root st) (tracked : Tracks s.arena links)
    (here : OpenAt d root p) (ok : Recorded s.arena d root r xs m) (clean : m.failure = none)
    (uniq : Unique r) (all : ∀ e ∈ d.children p, e.part ∈ xs)
    (run : admission.regions.Regions.record r s.arena st links p m = .ok (a,t)) :
    Billed z d p m t a := by
  rw [admission.regions.Regions.record.eq_def] at run
  cases p with
  | Body i =>
    obtain ⟨b,_,_,get,_⟩ := body_below (keep := fun _ => false) table here.1 [] none
    simp only [(Admit.body_iff ..).mpr get,bind_ok] at run
    cases stamp : b.module with
    | some j =>
      simp only [stamp,core.option.Option.is_some,Option.isSome_some,↓reduceIte,
        bind_ok,uncurry_apply_pair] at run
      exact after_save (k := 0#usize) (.idle z d _ uniq m) run
    | none =>
      simp only [stamp,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte] at run
      obtain ⟨⟨_,_,k⟩,first,run'⟩ := returned run
      obtain ⟨⟨_,u,w⟩,call,get'⟩ := returned first
      cases Result.ok_injective get'
      exact after_save (k := k) (union_cost h table sv tracked here
        (by simp [Relevant,rooted,get,stamp]) ok clean uniq all call) run'
  | Level i =>
    simp only [bind_ok,uncurry_apply_pair] at run
    exact after_save (k := 0#usize) (.idle z d _ uniq m) run
  | Expr _ | Rows _ _ | Head _ | Patterns _ =>
    obtain ⟨⟨_,_,k⟩,get,rest⟩ := returned run
    obtain ⟨⟨_,b,w⟩,call,get⟩ := returned get
    cases Result.ok_injective get
    exact after_save (k := k) (below_cost h table sv tracked here (by trivial)
      ok clean uniq all call) rest

end RustM4.HostRules.DottedAdmission
