import Proofs.M4.HostSlot

namespace RustM4.Host.Registration

open Aeneas.Std katlang_kernel RustM2

variable {g t u : graph.Graph} {i : graph.Instance} {a b : graph.Algorithm}
  {old : List graph.Algorithm} {v w : Accesses} {ds : List host.Declaration}

structure Published (g : graph.Graph) (v : Accesses) (old : List graph.Algorithm)
    (i : graph.Instance) (a : graph.Algorithm) (ds : List host.Declaration)
    (t : graph.Graph) (w : Accesses) : Prop where
  same : Fields g t
  members : t.members.val = g.members.val ++ ds.map (property i)
  metadata : w.val = v.val ++ ds.map (·.access)
  slots : ∃ ids, Last t old i {a with properties := ids} ∧
    ids.val.map (·.val) = a.properties.val.map (·.val) ++ List.range' g.members.val.length ds.length

theorem properties {it} (tail : Rest it ds) (last : Last g old i a)
    (members : g.members.val.length + ds.length ≤ Usize.max)
    (slots : a.properties.val.length + ds.length ≤ Usize.max)
    (accesses : v.val.length + ds.length ≤ Usize.max) :
    ∃ t w, host.declare_loop it g v i = .ok (t,w) ∧ Published g v old i a ds t w := by
  induction ds generalizing it g a v with
  | nil =>
    rw [host.declare_loop,exhausted tail,bind_ok]
    exact ⟨g,v,rfl,⟨rfl⟩,by simp,by simp,a.properties,last,by simp⟩
  | cons x ds ih =>
    obtain ⟨j,get,rest⟩ := more tail
    simp only [List.length_cons] at members slots accesses
    obtain ⟨u,put,info⟩ := insert last x (by omega) (by omega)
    obtain ⟨ids,appended,seq⟩ := info.slots
    obtain ⟨b,add,extended⟩ := RustM2.push v x.access (by omega)
    obtain ⟨t,w,run,ok⟩ := ih rest appended (v := b)
      (by simp [info.members];omega) (by simp [seq];omega) (by simp [extended];omega)
    obtain ⟨final,atEnd,order⟩ := ok.slots
    refine ⟨t,w,?_,info.same.trans ok.same,by simp [ok.members,info.members],
      by simp [ok.metadata,extended],final,atEnd,?_⟩
    · rw [host.declare_loop,get,bind_ok]
      unfold property at put
      simp [site,put,access,add,run]
    · simp [order,seq,info.members,List.range'_succ]

theorem declare (last : Last g old i a) (l : host.Level)
    (members : g.members.val.length + l.declarations.val.length ≤ Usize.max)
    (slots : a.properties.val.length + l.declarations.val.length ≤ Usize.max)
    (accesses : v.val.length + l.declarations.val.length ≤ Usize.max) :
    ∃ t w, host.declare g v i l = .ok (t,w) ∧
      Published g v old i {a with opens := l.opens,parent := l.parent} l.declarations.val t w := by
  let opened := {a with opens := l.opens}
  let ready := {opened with parent := l.parent}
  have first := last.put opened
  have final := first.put ready
  have tail := rest_start (alloc.vec.Vec.deref l.declarations)
  rw [deref_val] at tail
  obtain ⟨u,w,run,ok⟩ := properties tail
    final (v := v) members slots accesses
  refine ⟨u,w,?_,Fields.trans ⟨rfl⟩ ok.same,ok.members,ok.metadata,ok.slots⟩
  rw [host.declare,Lowering.edit last.get,bind_ok]
  simp [core.slice.Slice.iter]
  rw [Lowering.edit first.get,bind_ok]
  exact run

end RustM4.Host.Registration
