import Proofs.M4.HostLevel
import Proofs.M4.Builder

namespace RustM4.Host.Registration

open Aeneas.Std katlang_kernel RustM2

variable {g t u : graph.Graph} {i : graph.Instance} {a b : graph.Algorithm}
  {old : List graph.Algorithm} {v w : Accesses} {ds : List host.Declaration}

variable {l : host.Level} {ps : graph.Patterns} {xs : Parents}

theorem rest (fits : Fits g v ((l,ps)::xs)) (added : Adds g v l ps t w) : Fits t w xs := by
  obtain ⟨_,_,_,_,_,levels,views,_,members⟩ := added.entry
  have ID := added.fresh
  have access := added.access
  obtain ⟨cap,room,keys,total,storage⟩ := fits
  simp only [List.length_cons] at cap room keys
  have num : count ((l,ps)::xs) = l.declarations.val.length + count xs := by simp [count]
  rw [num] at total storage
  constructor
  · rw [levels,List.length_append,List.length_singleton]
    omega
  · rw [views,List.length_append,List.length_singleton]
    omega
  · omega
  · rw [members,List.length_append,List.length_map]
    omega
  · rw [access,List.length_append,List.length_map]
    omega

theorem pack {it} (tail : Rest it xs) (fits : Fits g v xs) :
    ∃ t w, host.submit_loop it g v = .ok (t,w) ∧ Packed g v xs t w := by
  induction xs generalizing it g v with
  | nil =>
    rw [host.submit_loop,exhausted tail,bind_ok]
    exact ⟨g,v,rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨j,get,after⟩ := more tail
    rcases x with ⟨l,ps⟩
    obtain ⟨u,b,step,added⟩ := one get fits
    obtain ⟨t,w,run,ok⟩ := ih after (rest fits added)
    exact ⟨t,w,step.trans run,.more added ok⟩

theorem register {s : host.Submission} (fresh : Registered s)
    (fits : Fits s.arena s.access s.parents.val) :
    ∃ t w, host.submit_loop ⟨alloc.vec.Vec.deref s.parents,0⟩ s.arena s.access = .ok (t,w) ∧
      Packed s.arena s.access s.parents.val t w ∧ Maps s t := by
  have tail := rest_start (alloc.vec.Vec.deref s.parents)
  rw [deref_val] at tail
  obtain ⟨t,w,run,packed⟩ := pack tail fits
  exact ⟨t,w,run,packed,Host.mapping fresh run⟩

end RustM4.Host.Registration
