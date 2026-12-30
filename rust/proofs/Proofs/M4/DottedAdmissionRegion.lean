import Proofs.M4.DottedAdmissionBilling

/-! Fold the per-part bills in the production survey's postorder. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural ParentGraph Regions RustM2
open Admit.Walk (Table Surveyed Finishes)

variable {z : Size} {block : Bool} {s : host.Submission} {d : Network} {root p : Part}
  {m t : Meter} {r a : Store} {xs : List Part} {st : Regions.Order} {links : Aliases}

private theorem next {ys : List Part} (h : Finishes d (xs ++ p::ys)) :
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

private def scan (g : graph.Graph) (o : Regions.Order) (links : Aliases) (it : Iter Part)
    (m : Meter) (r : Store) :=
  admission.regions.Regions.new_loop it g o.before o.after o.duplicate o.members o.repeated
    o.heads o.active o.shared o.identities m r links

private theorem scan_cost (h : familyChart z block s) (table : Table s.arena d)
    (sv : Surveyed s.arena d root st) (tracked : Tracks s.arena links)
    (all : st.after.val ⊆ d.nodes) (one : st.after.val.Nodup)
    {ys : List Part} (order : st.after.val = xs ++ ys)
    {it : Iter Part} (tail : Rest it ys) (before : Recorded s.arena d root r xs m)
    (uniq : Unique r) (run : scan s.arena st links it m r = .ok (t,a)) :
    Costs m t (ys.map (work z d)).sum (ys.map (space z)).sum := by
  induction ys generalizing m r xs it with
  | nil =>
    rw [scan,admission.regions.Regions.new_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact Costs.same _
  | cons p ys ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have there : p ∈ st.after.val := by simp [order]
    have here : OpenAt d root p := ⟨all there,(sv.reached p).mp there⟩
    have short := one.length_le_of_subset all
    rw [order,List.length_append,List.length_cons] at short
    have new : p ∉ xs := by
      have disj := (List.nodup_append.mp (order ▸ one : (xs ++ p::ys).Nodup)).2.2
      exact fun mem => disj p mem p List.mem_cons_self rfl
    have ready := next (order ▸ sv.finished : Finishes d (xs ++ p::ys))
    obtain ⟨u,b,first,_,recorded⟩ := collect table sv tracked here before (by omega) new ready
    have cont : scan s.arena st links j b u = .ok (t,a) := by
      unfold scan at run ⊢
      rw [admission.regions.Regions.new_loop,get,bind_ok] at run
      cases st
      simpa only [first,bind_ok,uncurry_apply_pair] using run
    intro x y fuel
    have charge := record_cost h table sv tracked here before fuel.clean uniq ready first
    have more := ih (xs := xs ++ [p]) (by simpa using order) rest recorded charge.unique cont
    exact (charge.debit.thenPay more) x y fuel

theorem region_cost (h : familyChart z block s) (table : Table s.arena d)
    (sv : Surveyed s.arena d root st) (here : root ∈ d.nodes) (one : st.after.val.Nodup)
    (run : admission.regions.Regions.new s.arena st m = .ok (r,t)) :
    Costs m t (st.after.val.map (work z d)).sum (st.after.val.map (space z)).sum := by
  obtain ⟨links,index,tracked⟩ := alias_names s.arena
  obtain ⟨ix,make,ok,len,absent⟩ := Ownership.empty Usize
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new (alloc.vec.Vec graph.Name))
    (alloc.vec.Vec.new _) (by simp;have := RustM2.room;omega)
  let init : Store := ⟨v,ix,alloc.vec.Vec.new _⟩
  have start : Recorded s.arena d root init [] m :=
    ⟨⟨ok,by simp [init,len],by simp [init,eq],⟨alloc.vec.Vec.new _,by simp [init,eq],rfl⟩,
      by simp [Absent,init],by simp,fun _ _ => absent _ _⟩,by simp,by simp,by simp⟩
  have unique : Unique init := by simp [Unique,init,eq]
  have rest : Rest ⟨alloc.vec.Vec.deref st.after,0⟩ st.after.val := by simp [Rest]
  simp only [admission.regions.Regions.new,make,push,index,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨⟨w,u⟩,loop,final⟩ := returned run
  have pay := scan_cost h table sv tracked (surveyed_nodes table here sv) one
    (by simp) rest start unique (t := w) (a := u) loop
  obtain ⟨b,_,final⟩ := returned final
  cases b with
  | false => cases Result.ok_injective final; exact pay
  | true =>
    obtain ⟨_,_,final⟩ := returned final
    cases Result.ok_injective final
    exact pay

end RustM4.HostRules.DottedAdmission
