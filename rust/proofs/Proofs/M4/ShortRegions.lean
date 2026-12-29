import Proofs.M4.RegionRecord
import Relations.M4.ShortWalk

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order} {r : Store}

structure Vacant (r : Store) : Prop where
  one : r.lists.val.length = 1
  ok : Aligned r.places
  empty : ∀ p, ReadsAt r p 0#usize []

private theorem empty_below (table : Table g d) (here : p ∈ d.nodes) (empty : Vacant r)
    {es : List Arc} {i : Usize} (tail : (d.children p).drop i.val = es) :
    admission.regions.Regions.below_loop r g p 0#usize false i = .ok (0#usize,false) := by
  induction es generalizing i with
  | nil =>
    have last : (d.children p)[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    rw [admission.regions.Regions.below_loop,child (table.read _ here),last,bind_ok]
  | cons e es ih =>
    have gt : i.val < (d.children p).length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons gt] at tail
    obtain ⟨hd,tl⟩ := List.cons.inj tail
    have get : (d.children p)[i.val]? = some e := by simp [gt,hd]
    have inc : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      RustM3.add_val _ _ (by have := table.bounded _ here;simp;omega)
    rw [admission.regions.Regions.below_loop,child (table.read _ here),get,bind_ok]
    simp only [(empty.empty e.part).place empty.ok,bind_ok,lift,↓reduceIte,uncurry_apply_pair]
    exact ih (by rwa [inc])

private theorem empty_record (links : Aliases) (table : Table g d) (here : p ∈ d.nodes) (empty : Vacant r)
    (plain : simple p) (m : Meter) :
    admission.regions.Regions.record r g s links p m = .ok (r,m) := by
  have below : admission.regions.Regions.below r g s links p m = .ok (0#usize,r,m) := by
    rw [admission.regions.Regions.below,empty_below (i := 0#usize) (es := d.children p)
      table here empty (by simp),bind_ok]
    rfl
  cases p with
  | Body => exact False.elim plain
  | Level => simp [admission.regions.Regions.record]
  | Expr | Rows | Patterns | Head => simp [admission.regions.Regions.record,below]

private theorem empty_loop (links : Aliases) (table : Table g d) (empty : Vacant r)
    {xs : List Part} (plain : ∀ p ∈ xs, simple p) (all : xs ⊆ d.nodes) {it : Iter Part} (tail : Rest it xs) (m : Meter) :
    admission.regions.Regions.new_loop it g s.before s.after s.duplicate s.members s.repeated
      s.heads s.active s.shared s.identities m r links = .ok (r,m) := by
  induction xs generalizing it with
  | nil => rw [admission.regions.Regions.new_loop,exhausted tail,bind_ok];rfl
  | cons p xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have keep := empty_record (s := s) links table (all List.mem_cons_self) empty (plain _ List.mem_cons_self) m
    have next := ih (fun q mem => plain q (List.mem_cons_of_mem _ mem)) (fun _ h => all (List.mem_cons_of_mem _ h)) rest
    rw [admission.regions.Regions.new_loop,get,bind_ok]
    cases s
    simp [keep,next]

theorem vacant (table : Table g d) (plain : ∀ p ∈ s.after.val, simple p)
    (all : s.after.val ⊆ d.nodes)
    (m : Meter) :
    ∃ r, admission.regions.Regions.new g s m = .ok (r,m) ∧ Vacant r := by
  obtain ⟨links,index,_⟩ := alias_names g
  obtain ⟨ix,make,ok,_,absent⟩ := empty Usize
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new (alloc.vec.Vec graph.Name))
    (alloc.vec.Vec.new _) (by simp;have := RustM2.room;omega)
  have holds : Vacant ⟨v,ix,alloc.vec.Vec.new _⟩ :=
    ⟨by simp [eq],ok,fun _ => ⟨⟨none,absent _ _,rfl⟩,alloc.vec.Vec.new _,by simp [eq],by simp⟩⟩
  have rest : Rest ⟨alloc.vec.Vec.deref s.after,0⟩ s.after.val := by simp [Rest]
  have run := empty_loop (s := s) links table holds plain all rest m
  refine ⟨_,?_,holds⟩
  simp [admission.regions.Regions.new,make,push,index,core.slice.Slice.iter,
    run,admission.regions.Regions.has_dependencies,UScalar.lt_equiv,holds.one]

end RustM4.HostRules.Regions
